#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Raw-scan, compile once, translate warning-checked BEAM abstract_code."""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import re
import sys
import erltool
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'Core/Frontend'))
from lean_module import lean_str, render

BIN = {'+':'add','-':'sub','*':'mul','div':'div','rem':'rem','==':'eq','=:=':'eq',
       '/=':'ne','=/=':'ne','<':'lt','=<':'le','>':'gt','>=':'ge','++':'append',
       'and':'and','or':'or','xor':'xor','andalso':'andalso','orelse':'orelse',
       'band':'band','bor':'bor','bxor':'bxor','bsl':'bsl','bsr':'bsr','/':'fdiv'}
UN = {'+':'plus','-':'neg','not':'not','bnot':'bnot'}
BIFS = {'length/1','hd/1','tl/1','element/2','tuple_size/1','abs/1','min/2','max/2','is_integer/3',
        'is_integer/1','is_number/1','is_atom/1','is_list/1','is_tuple/1','is_boolean/1',
        'error/1','throw/1','exit/1','is_map/1','is_float/1','trunc/1',
        'error/2','is_function/2','round/1'}
# Library entries modelled by the interpreter (Interp.lean evalBif): BIFs implemented in C
# (lists:reverse/2, lists:member/2), the two sorts (lists:usort/1, lists:ukeysort/2 with
# position 1: library models), and math:log/1 (the environment, Program.mathLog).
LIBS = {'lists:sublist/2','lists:nthtail/2','lists:reverse/1','lists:duplicate/2',
        'maps:get/2','maps:get/3','lists:reverse/2','lists:member/2','lists:usort/1',
        'lists:ukeysort/2','math:log/1'}
GUARD_BIFS = BIFS - {'error/1','throw/1','exit/1','error/2'}
# OTP modules whose functions --link may translate into the same program (verbatim
# installed sources, slice mode), named `mod:name/arity`.
LINKABLE = {'lists','orddict','ordsets'}
HANDLED_NODES = {'atom','attribute','block','call','case','clause','cons','eof','function',
                 'if','integer','match','nil','op','remote','tuple','var',
                 'fun','map','map_field_assoc','map_field_exact','float','try','lc','generate'}
# Attributes without run-time meaning: accepted and ignored (payloads never walked).
# -doc/-moduledoc never reach the abstract code; the raw scanner skips their text.
# -deprecated is the only `attribute:other` the raw scanner lets through.
IGNORED_ATTRS = {'spec','type','opaque','export_type','deprecated','dialyzer'}
# Integer operators that bind nothing and fail only with an error exception: siblings
# built from these and local calls may all be fallible (see ordfree).
ARITH = {'+','-','*','div','rem','==','=:=','/=','=/=','<','=<','>','>=',
         'band','bor','bxor','bsl','bsr','/'}

def classification(kinds):
    out = {}
    for k in kinds:
        group, name = k.split(':',1)
        ok = ((group == 'node' and name in HANDLED_NODES) or
              (group == 'attribute' and name in {'module','export','file','compile'} | IGNORED_ATTRS - {'deprecated'}) or
              k == 'attribute:other' or
              (group == 'binary' and name in BIN) or (group == 'unary' and name in UN))
        why = 'context and static restrictions below'
        if group == 'attribute' and name in IGNORED_ATTRS: why = 'accepted and ignored (no run-time meaning)'
        if k == 'attribute:compile': why = 'only {inline, [F/A]}: inlining preserves meaning'
        if k == 'attribute:other': why = 'only -deprecated and -dialyzer, accepted and ignored; others rejected by the raw scanner'
        out[k] = ('handled',why) if ok else ('rejected', f'{k} outside slice')
    return out

class Reject(Exception):
    pass

def atom(x):
    if not isinstance(x,dict) or set(x) != {'a'}:
        raise RuntimeError('expected AST atom')
    return x['a']

def tup(x):
    if not isinstance(x,dict) or set(x) != {'t'}:
        raise RuntimeError('expected AST tuple')
    return x['t']

def node(x):
    t = tup(x)
    return atom(t[0]), t

def ls(xs):
    return '[' + ', '.join(xs) + ']'

def lit(kind, t):
    if kind == 'integer': return f'(.int ({t[2]}))'
    if kind == 'float':
        v = t[2]
        if not (isinstance(v, dict) and set(v) == {'fb'} and isinstance(v['fb'], int) and 0 <= v['fb'] < 2**64):
            raise RuntimeError('expected float bits')
        return f'(.float {v["fb"]})'
    if kind == 'atom': return f'(.atom {lean_str(atom(t[2]))})'
    if kind == 'nil': return '.nil'
    raise Reject(f'pattern {kind}')

class Translator:
    def __init__(self, forms, raw=None, entries=None, opaque=(), prefix='', links=None, module=None):
        self.forms = forms
        # A linked module's functions are named `mod:name/arity` (prefix 'mod:'); `links`
        # maps each linked module to the name/arity keys translated from it.
        self.prefix = prefix
        self.links = links or {}
        self.module = module
        self.funcs = {}
        self.exports = set()
        self.edges = []
        for f in forms:
            k,t = node(f)
            if k == 'attribute':
                a = atom(t[2])
                if a == 'export':
                    self.exports |= {f'{atom(tup(x)[0])}/{tup(x)[1]}' for x in t[3]}
                elif a == 'compile':
                    v = t[3]
                    if not (isinstance(v, dict) and 't' in v and len(tup(v)) == 2 and atom(tup(v)[0]) in {'inline','no_auto_import'}):
                        raise Reject('attribute compile')
                elif a not in {'file','module'} | IGNORED_ATTRS: raise Reject(f'attribute {a}')
            elif k == 'function':
                name = atom(t[2])
                if name.startswith('lhl_') or name == 'module_info': raise Reject('reserved name')
                if len(name) > 32 or t[3] > 32: raise Reject('function size')
                self.funcs[f'{name}/{t[3]}'] = t
            elif k != 'eof': raise Reject(f'node {k}')
        raw = raw or {}
        if not set(raw) <= set(self.funcs): raise RuntimeError('raw reasons name unknown functions')
        # Opaque functions: named by the caller, referenced only by `fun F/A` values, never
        # translated; applying such a fun value is stuck in the interpreter.
        self.opaque = set(opaque)
        for o in self.opaque:
            if o not in self.funcs: raise Reject(f'opaque entry {o}')
        if entries is not None:
            for e in entries:
                if e not in self.funcs or e in self.opaque: raise Reject(f'slice entry {e}')
            keep = self.reach(entries)
            self.funcs = {k:v for k,v in self.funcs.items() if k in keep}
            self.exports &= keep
        for key in self.funcs:
            if key in raw: raise Reject(f'{raw[key]} (in {key})' if entries is not None else raw[key])
        if len(self.funcs) > 256: raise Reject('function count')

    def reach(self, entries):
        """The functions a slice translates: the entries and every local function a
        static call or a `fun F/A` value in them reaches (any call node naming a defined
        name/arity, any local fun reference), except the named opaque functions, which
        only fun references may reach (a static call to one is rejected)."""
        def callees(x, out):
            if isinstance(x, dict) and set(x) == {'t'}:
                t = x['t']
                if t and t[0] == {'a':'call'} and len(t) == 4:
                    tg = tup(t[2])
                    if atom(tg[0]) == 'atom':
                        key = f'{atom(tg[2])}/{len(t[3])}'
                        if key in self.opaque: raise Reject(f'static call to opaque {key}')
                        if key in self.funcs: out.add(key)
                if t and t[0] == {'a':'fun'} and len(t) == 3:
                    ft = tup(t[2])
                    if atom(ft[0]) == 'function' and len(ft) == 3:
                        key = f'{atom(ft[1])}/{ft[2]}'
                        if key in self.funcs and key not in self.opaque: out.add(key)
                for y in t: callees(y, out)
            elif isinstance(x, list):
                for y in x: callees(y, out)
            return out
        seen, todo = set(), list(entries)
        while todo:
            f = todo.pop()
            if f in seen: continue
            seen.add(f)
            todo.extend(callees(self.funcs[f][4], set()))
        return seen

    def slot(self, name):
        if name not in self.slots:
            self.slots[name] = len(self.slots)
        if len(self.slots) > 128: raise Reject('variable count')
        return self.slots[name]

    def pat(self,x):
        k,t = node(x)
        if k == 'var':
            name = atom(t[2])
            return '.wild' if name == '_' else f'(.var {self.slot(name)})'
        if k in {'integer','atom','nil'}: return f'(.lit {lit(k,t)})'
        if k == 'map':
            if len(t) != 3: raise Reject('map update pattern')
            ks, ps = [], []
            for f in t[2]:
                fk, ft = node(f)
                if fk != 'map_field_exact': raise Reject(f'map pattern {fk}')
                kk, kt = node(ft[2])
                if kk not in {'integer','atom'}: raise Reject('map pattern key')
                ks.append(lit(kk, kt)); ps.append(self.pat(ft[3]))
            if len(set(ks)) != len(ks): raise Reject('map pattern repeated key')
            return f'(.map {ls(ks)} {ls(ps)})'
        if k == 'tuple': return f'(.tuple {ls([self.pat(y) for y in t[2]])})'
        if k == 'cons': return f'(.cons {self.pat(t[2])} {self.pat(t[3])})'
        if k == 'match': return f'(.alias {self.pat(t[2])} {self.pat(t[3])})'
        if k == 'op':
            if len(t) == 4 and atom(t[2]) in {'+','-'} and node(t[3])[0] == 'integer':
                z = tup(t[3])[2] * (-1 if atom(t[2]) == '-' else 1)
                return f'(.lit (.int ({z})))'
            raise Reject('pattern operator')
        raise Reject(f'pattern {k}')

    def safe(self,x):
        k,t = node(x)
        if k in {'var','integer','atom','nil','float'}: return True
        if k == 'tuple': return all(self.safe(y) for y in t[2])
        if k == 'cons': return self.safe(t[2]) and self.safe(t[3])
        # A local fun reference names a translated or opaque function: no failure.
        if k == 'fun': return atom(tup(t[2])[0]) == 'function' and len(tup(t[2])) == 3
        # Map construction with literal integer/atom keys and safe values cannot fail.
        if k == 'map' and len(t) == 3:
            return all(node(f)[0] == 'map_field_assoc' and node(tup(f)[2])[0] in {'integer','atom'}
                       and self.safe(tup(f)[3]) for f in t[2])
        # Unary sign on a literal is total and has no binding.
        if k == 'op' and len(t) == 4 and atom(t[2]) in {'+','-'} and node(t[3])[0] == 'integer': return True
        return False

    def ordfree(self,x):
        """Binding-free arithmetic and local calls over variables and literals. Its only
        effects are an exception or non-termination (fuel), never a binding: the
        interpreter's sibling-agreement check (Interp.lean, evalList/agree) then makes
        the outcome independent of the evaluation order, or stuck. Whitelisted BIF calls are
        included: each is pure (a value or an exception, no binding)."""
        k,t = node(x)
        if self.safe(x): return True
        if k == 'op' and len(t) == 4: return atom(t[2]) in {'+','-'} and self.ordfree(t[3])
        if k == 'op' and len(t) == 5: return atom(t[2]) in ARITH and self.ordfree(t[3]) and self.ordfree(t[4])
        if k == 'tuple': return all(self.ordfree(y) for y in t[2])
        if k == 'cons': return self.ordfree(t[2]) and self.ordfree(t[3])
        if k == 'map' and len(t) == 3:
            return all(node(f)[0] == 'map_field_assoc' and node(tup(f)[2])[0] in {'integer','atom'}
                       and self.ordfree(tup(f)[3]) for f in t[2])
        if k == 'lc':
            # A comprehension restores the locals it binds: binding-free from outside.
            quals = t[3]
            return (self.safe(t[2]) and bool(quals) and node(quals[0])[0] == 'generate'
                    and self.ordfree(tup(quals[0])[3]) and all(self.ordfree(q) for q in quals[1:]))
        if k == 'call':
            tk,tt = node(t[2])
            if tk == 'var': return all(self.ordfree(y) for y in t[3])
            if tk == 'remote':
                if node(tt[2])[0] != 'atom' or node(tt[3])[0] != 'atom': return False
                mod,name = atom(tup(tt[2])[2]),atom(tup(tt[3])[2])
                key = f'{name}/{len(t[3])}' if mod == 'erlang' else f'{mod}:{name}/{len(t[3])}'
                linked = self.remote_target(mod, name, len(t[3])) is not None
                return ((mod == 'erlang' and key in BIFS) or key in LIBS or linked) and all(self.ordfree(y) for y in t[3])
            if tk != 'atom': return False
            key = f'{atom(tt[2])}/{len(t[3])}'
            # Whitelisted BIFs and library entries are pure: a value or an exception.
            return (key in self.funcs or key in BIFS) and all(self.ordfree(y) for y in t[3])
        return False

    def remote_target(self, mod, name, arity):
        """The program key a remote call `mod:name/arity` calls, if it is a translated
        function: a linked module's (`mod:name/arity`), or this module's own (a fully
        qualified self call)."""
        k = f'{name}/{arity}'
        if mod in self.links and k in self.links[mod]: return f'{mod}:{k}'
        if mod == self.module and k in self.funcs: return self.prefix + k
        return None

    def allvars(self, x, out):
        if isinstance(x, dict) and set(x) == {'t'}:
            t = x['t']
            if t and t[0] == {'a':'var'}: out.add(atom(t[2]))
            for y in t: self.allvars(y, out)
        elif isinstance(x, list):
            for y in x: self.allvars(y, out)
        return out

    def patvars(self, x, out):
        """Variables in pattern positions (match left sides, clause heads) inside x."""
        if isinstance(x, dict) and set(x) == {'t'}:
            t = x['t']
            if t and t[0] == {'a':'match'}: self.allvars(t[2], out)
            if t and t[0] == {'a':'clause'}: self.allvars(t[2], out)
            for y in t: self.patvars(y, out)
        elif isinstance(x, list):
            for y in x: self.patvars(y, out)
        return out

    def lone(self, xs, i):
        """Sibling i may be any expression (bindings included) when every other sibling
        is order-free (pure, binding-free) and none of them names a variable that sibling
        i binds. The interpreter's agreement check then makes the outcome and the
        bindings the same in every order (siblings have no other effect)."""
        others = [z for j, z in enumerate(xs) if j != i]
        if not all(self.ordfree(z) for z in others): return False
        names = set()
        for z in others: self.allvars(z, names)
        return not (self.patvars(xs[i], set()) & names)

    def unordered(self,xs,guard):
        # Several fallible siblings are admitted when all are order-free (above), or all
        # but one, which binds no variable the others name (lone).
        if guard or sum(not self.safe(x) for x in xs) <= 1: return
        if all(self.ordfree(x) for x in xs): return
        bad = [i for i, x in enumerate(xs) if not self.ordfree(x)]
        if len(bad) == 1 and self.lone(xs, bad[0]): return
        raise Reject('evaluation order')

    def kids(self, xs, body, guard):
        """Translate unordered siblings. A sibling may hold a binding construct (a
        begin/end block from a macro, a match, case or if) only where its parent may, and
        only when every other sibling is safe (variables, literals, constructors of those:
        no binding, no failure), so the outcome and the bindings are the same in every
        evaluation order; the compiler rejects uses of its bindings by the siblings."""
        out = []
        for i, y in enumerate(xs):
            ok = body and not guard and (all(self.safe(z) for j, z in enumerate(xs) if j != i)
                                         or self.lone(xs, i))
            out.append(self.expr(y, body=ok, guard=guard))
        return out

    def expr(self,x,*,body=False,tail=False,guard=False):
        k,t = node(x)
        if k in {'integer','atom','nil','float'}: return f'(.lit {lit(k,t)})'
        if k == 'var': return f'(.var {self.slot(atom(t[2]))})'
        if k == 'fun':
            ft = tup(t[2])
            if atom(ft[0]) != 'function' or len(ft) != 3: raise Reject('fun expression (only local fun F/A)')
            key = f'{atom(ft[1])}/{ft[2]}'
            if key not in self.funcs and key not in self.opaque: raise Reject(f'fun reference {key}')
            if guard: raise Reject('guard fun')
            return f'(.funref {lean_str(self.prefix + key)} {ft[2]})'
        if k == 'map':
            if len(t) != 3: raise Reject('map update')
            ks, vs = [], []
            for f in t[2]:
                fk, ft = node(f)
                if fk != 'map_field_assoc': raise Reject(f'map construction {fk}')
                ks.append(ft[2]); vs.append(ft[3])
            self.unordered(ks + vs, guard)
            if guard: raise Reject('guard map')
            es = self.kids(ks + vs, body, guard)
            return f'(.mapNew {ls(es[:len(ks)])} {ls(es[len(ks):])})'
        if k == 'tuple':
            self.unordered(t[2],guard)
            return f'(.tuple {ls(self.kids(t[2],body,guard))})'
        if k == 'cons':
            self.unordered(t[2:4],guard)
            h, tl = self.kids(t[2:4],body,guard)
            return f'(.cons {h} {tl})'
        if k == 'op':
            op = atom(t[2])
            if len(t) == 4:
                if op not in UN: raise Reject(f'unary operator {op}')
                return f'(.un .{UN[op]} {self.expr(t[3],body=body,guard=guard)})'
            if op not in BIN: raise Reject(f'binary operator {op}')
            if op not in {'andalso','orelse'}: self.unordered(t[3:5],guard)
            if op in {'andalso','orelse'}:
                a,b = [self.expr(y,guard=guard) for y in t[3:5]]
                return f'(.{op} {a} {b})'
            a,b = self.kids(t[3:5],body,guard)
            return f'(.bin .{BIN[op]} {a} {b})'
        if k == 'call':
            target,args = t[2],t[3]
            self.unordered(args,guard)
            tk,tt = node(target)
            if tk == 'atom':
                key = f'{atom(tt[2])}/{len(args)}'
                if key in self.funcs:
                    if guard: raise Reject('guard local call')
                    self.edges.append((self.current,key,tail))
                    ctor = 'call'
                    key = self.prefix + key
                elif key in BIFS: ctor = 'bif'
                else: raise Reject(f'BIF {key}')
            elif tk == 'var':
                if guard: raise Reject('guard fun application')
                self.unordered([target] + args, guard)
                # A dynamic call: unknown callee for the recursion check (see translate).
                self.edges.append((self.current, None, tail))
                es = self.kids([target] + args, body, guard)
                return f'(.apply {es[0]} {ls(es[1:])})'
            elif tk == 'remote':
                if node(tt[2])[0] != 'atom' or node(tt[3])[0] != 'atom': raise Reject('dynamic remote call')
                mod,name = atom(tup(tt[2])[2]),atom(tup(tt[3])[2])
                key = f'{name}/{len(args)}' if mod == 'erlang' else f'{mod}:{name}/{len(args)}'
                if (mod == 'erlang' and key in BIFS) or key in LIBS: ctor = 'bif'
                elif self.remote_target(mod, name, len(args)) is not None:
                    if guard: raise Reject('guard remote call')
                    key = self.remote_target(mod, name, len(args))
                    self.edges.append((self.current, key, tail))
                    ctor = 'call'
                else: raise Reject(f'remote call {mod}:{name}')
            else: raise Reject(f'dynamic call {tk}')
            if guard and key not in GUARD_BIFS: raise Reject(f'guard BIF {key}')
            return f'(.{ctor} {lean_str(key)} {ls(self.kids(args,body,guard))})'
        if k == 'lc':
            # [Head || Pat <- Gen, F1, ..., Fk]: one generator, then filters that are not
            # guard tests (a fun application or a local call: their exceptions propagate
            # and a non-boolean value is bad_filter); a failure-free head, so evaluating
            # it before or after the rest of the list is not observable.
            head, quals = t[2], t[3]
            if not quals or node(quals[0])[0] != 'generate': raise Reject('comprehension shape (one generator first)')
            if not self.safe(head): raise Reject('comprehension head (only failure-free terms)')
            g = tup(quals[0])
            fs = []
            for q in quals[1:]:
                qk, qt = node(q)
                if qk == 'generate' or qk in {'b_generate','m_generate','generate_strict'}: raise Reject('comprehension with several generators')
                if qk != 'call' or node(qt[2])[0] not in {'var','atom'} or (node(qt[2])[0] == 'atom' and f'{atom(tup(qt[2])[2])}/{len(qt[3])}' not in self.funcs):
                    raise Reject('comprehension filter (only a fun application or a local call)')
                fs.append(self.expr(q))
            if guard: raise Reject('guard comprehension')
            return f'(.lc {self.expr(head)} {self.pat(g[2])} {self.expr(g[3])} {ls(fs)})'
        if k == 'try':
            # try Body [of Clauses] catch Class:Reason -> ... end, without after and
            # without a stack trace variable; a binding construct (body positions only).
            if not body or guard: raise Reject('nested binding construct try')
            if t[5]: raise Reject('try ... after')
            cs = []
            for c in t[4]:
                ck, ct = node(c)
                if ck != 'clause' or len(ct[2]) != 1 or node(ct[2][0])[0] != 'tuple': raise Reject('catch clause shape')
                cls, reason, stack = tup(ct[2][0])[2]
                if node(stack)[0] != 'var' or atom(tup(stack)[2]) != '_': raise Reject('catch stack trace variable')
                ps = ls([self.pat(cls), self.pat(reason)])
                gs = ls([ls([self.expr(e,guard=True) for e in g]) for g in ct[3]])
                cs.append(f'(.mk {ps} {gs} {self.body(ct[4],False)})')
            ofs = [self.clause(y, False) for y in t[3]]
            return f'(.tryOf {self.body(t[2],False)} {ls(ofs)} {ls(cs)})'
        if k in {'match','case','if','block'}:
            if not body or guard: raise Reject(f'nested binding construct {k}')
            if k == 'match': return f'(.match {self.pat(t[2])} {self.expr(t[3],body=True)})'
            if k == 'case': return f'(.case {self.expr(t[2])} {ls([self.clause(y,tail) for y in t[3]])})'
            if k == 'if': return f'(.ite {ls([self.clause(y,tail) for y in t[2]])})'
            return f'(.block {self.body(t[2],tail)})'
        raise Reject(f'node {k}')

    def body(self,es,tail):
        return ls([self.expr(x,body=True,tail=tail and i==len(es)-1) for i,x in enumerate(es)])

    def clause(self,x,tail):
        k,t = node(x)
        if k != 'clause': raise Reject(f'node {k}')
        ps = ls([self.pat(p) for p in t[2]])
        gs = ls([ls([self.expr(e,guard=True) for e in g]) for g in t[3]])
        return f'(.mk {ps} {gs} {self.body(t[4],tail)})'

    def translate(self):
        out = []
        for key,t in self.funcs.items():
            self.current = key
            self.slots = {}
            try:
                cs = ls([self.clause(c,True) for c in t[4]])
            except Reject as e:
                raise Reject(f'{e} (in {key})')
            out.append('{ name := '+lean_str(self.prefix + key)+', exported := '+str(key in self.exports).lower()+', clauses := '+cs+' }')
        # Non-tail recursion is accepted: an Erlang process stack grows on the heap (no
        # fixed depth limit; exhaustion is a resource kill, a harness error), and the
        # interpreter nests such frames within its structural fuel (FUEL, never a value).
        return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--src',required=True)
    ap.add_argument('--module',default='T')
    ap.add_argument('--slice',help='comma-separated name/arity entries: translate their reach set only')
    ap.add_argument('--link',help='comma-separated mod:name/arity entries of OTP stdlib modules (lists, orddict, ordsets): translate their reach set into the same program, named mod:name/arity')
    ap.add_argument('--opaque',help='comma-separated name/arity: functions referenced only by fun values, left untranslated (applying them is stuck)')
    a = ap.parse_args()
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',a.module): raise ValueError('invalid Lean module namespace')
    try:
        entries = None
        if a.slice is not None:
            entries = [e for e in a.slice.split(',') if e]
            if not entries or not all(re.fullmatch(r'[a-z][A-Za-z0-9_@]*/[0-9]+',e) for e in entries):
                raise ValueError('invalid --slice entries')
        data = erltool.script('compile-slice' if entries else 'compile',a.src)
        if 'reject' in data: raise Reject(data['reject'])
        opaque = [e for e in (a.opaque or '').split(',') if e]
        if not all(re.fullmatch(r'[a-z][A-Za-z0-9_@]*/[0-9]+',e) for e in opaque):
            raise ValueError('invalid --opaque entries')
        if opaque and entries is None: raise ValueError('--opaque needs --slice')
        links = {}
        for e in [e for e in (a.link or '').split(',') if e]:
            m = re.fullmatch(r'([a-z][a-z_]*):([a-z][A-Za-z0-9_@]*/[0-9]+)', e)
            if not m or m.group(1) not in LINKABLE: raise Reject(f'link entry {e}')
            links.setdefault(m.group(1), []).append(m.group(2))
        linked, keys = [], {}
        for mod, ents in sorted(links.items()):
            src = erltool.stdlib_src(mod)
            ld = erltool.script('compile-slice', src)
            if 'reject' in ld: raise Reject(f'{ld["reject"]} (linked {mod})')
            lt = Translator(ld['forms'], ld.get('raw'), ents, (), prefix=f'{mod}:', links=keys, module=mod)
            keys[mod] = set(lt.funcs)
            linked.append(lt)
        main_t = Translator(data['forms'],data.get('raw'),entries,opaque,links=keys,module=data.get('module'))
        if len(main_t.funcs) + sum(len(lt.funcs) for lt in linked) > 256: raise Reject('function count')
        funcs = main_t.translate()
        for lt in linked:
            try: funcs += lt.translate()
            except Reject as e: raise Reject(f'{e} (linked {lt.module})')
        text = render(a.module,Path(a.src).name,'erl2lhl.py',funcs,
                      imports='Erlang.Semantics.Interp',opens='Erlang')
        print(text.replace('open Erlang\n','open Erlang\nset_option maxRecDepth 100000\n'))
    except Reject as e:
        print('REJECT '+str(e).replace('\n',' '),file=sys.stderr)
        sys.exit(3)

if __name__ == '__main__': main()
