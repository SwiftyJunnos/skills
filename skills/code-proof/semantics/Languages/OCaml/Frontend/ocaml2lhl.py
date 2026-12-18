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

"""Compile-first, fail-closed Typedtree 5.5.1 translator. Exit 3 only for Reject."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import ocamltool
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'Core/Frontend'))
import lean_module

class Reject(Exception):
    pass

def reject(reason):
    import os
    if os.environ.get('LHL_TRACE'):
        import traceback; traceback.print_stack(limit=6)
    raise Reject(reason)

MIN, MAX = -(2**62), 2**62-1
LIB_MODE=[False]
# Types are deliberately monomorphic: int list/option, recursively nested tuples.
def typename(t, fnok=False, strok=False):
    """fnok: a parameter or argument position, the only place a function value may be
    (`.fn`); a type variable is `.any` (OCaml's typing fixes it at each use)."""
    if t and t[0] == 'variable': return '.any'
    if t and t[0] == 'arrow' and len(t) > 3 and t[3]: reject('type outside slice: labelled arrow')
    if fnok and t and t[0] == 'arrow': return '.fn'
    if t == ['int']: return '.int'
    if t == ['bool']: return '.bool'
    if t == ['unit']: return '.unit'
    # string: a pass-through value only, a parameter or a call argument (a
    # parameter passed on, a printable ASCII literal); no operation on it is in
    # the slice, and no result, let binding or handler payload has this type
    if t == ['string'] and strok and LIB_MODE[0]: return '.string'
    if t == ['list', ['int']]: return '.list'
    if t == ['option', ['int']]: return '.option'
    if t and t[0] == 'tuple': return '(.tuple [' + ', '.join(typename(x, fnok) for x in t[1:]) + '])'
    reject('type outside slice: ' + str(t))

def ground(t):
    """No type variable and no function inside: structural equality is total there."""
    if (t and t[0] == 'variable') or (t and t[0] in ('arrow','labelled')): return False
    # library mode's pass-through string (no equality on it in that slice)
    if t == ['string'] and LIB_MODE[0]: return False
    return all(ground(x) for x in t[1:] if isinstance(x, list))

def full_arrow(t):
    """The arity of a function type whose final result is a ground non-function type."""
    n = 0
    while t and t[0] == 'arrow':
        if len(t) > 3 and t[3]: reject('labelled function value')
        n += 1; t = t[2]
    if not ground(t): reject('function value result type')
    return n

OPNAME = re.compile(r'[!$%&*+\-./:<=>?@^|~]+')
LITERAL_DIV = {'div','mod'}

OPS = {
    '+':('add',2,True), '-':('sub',2,True), '*':('mul',2,True), '/':('div',2,False),
    '\\#mod':('mod',2,False), '~-':('neg',1,True), 'abs':('abs',1,True),
    '=':('eq',2,True), '<>':('ne',2,True), '<':('lt',2,True), '<=':('le',2,True),
    '>':('gt',2,True), '>=':('ge',2,True), 'min':('min',2,True), 'max':('max',2,True),
    'not':('not',1,True), '@':('append',2,True), 'fst':('fst',1,True), 'snd':('snd',1,True),
    'List.length':('length',1,True), 'List.rev':('rev',1,True), 'List.hd':('hd',1,False),
    'List.tl':('tl',1,False), 'List.nth':('nth',2,False), 'List.append':('append',2,True),
    'compare':('compare',2,True), 'pred':('pred',1,True), 'succ':('succ',1,True),
}
RESERVED_EXNS = {'Match_failure','Assert_failure','Invalid_argument','Failure','Not_found',
 'Division_by_zero','Exit','Stack_overflow','Out_of_memory','Sys_error','End_of_file',
 'Sys_blocked_io','Undefined_recursive_module'}
HANDLED = {'Texp_ident','Texp_constant','Texp_let','Texp_function','Texp_apply','Texp_match',
 'Texp_try','Texp_tuple','Texp_construct','Texp_ifthenelse','Texp_sequence','Tstr_value',
 'Tstr_exception','Tpat_any','Tpat_var','Tpat_constant','Tpat_tuple','Tpat_construct','Tpat_value',
 'Tpat_constraint','Texp_constraint','Const_int','Const_string','Total','Nonrecursive','Recursive',
 'Nolabel','Arg','Tparam_pat','Tfunction_body','Tfunction_cases','Cstr_tuple','Text_decl',
 'Ttyp_constr','Ttyp_tuple','Ttyp_arrow','Value_pattern','Computation_pattern','Value','Computation','Closed',
 'Tstr_module','Tmod_structure'}

CLASSIFICATION = json.loads((Path(__file__).parent / 'classification.json').read_text())
# Constructors handled in library mode only, with the policies in FEATURES.md
# ("Library mode"): labelled parameters and full labelled applications; string
# literals pass through; a signature-constrained structure is a uid scope.
LIB_HANDLED = {'asttypes.arg_label.Labelled', 'typedtree.module_expr_desc.Tmod_constraint',
               'parsetree.module_expr_desc.Pmod_constraint'}
KNOWN = {k.rsplit('.',1)[1] for k in CLASSIFICATION}
SYNTHETIC = {'labelled argument', 'labelled tuple'}

def check_node(x):
    k = x.get('k')
    if k not in KNOWN and k not in SYNTHETIC:
        raise RuntimeError('unclassified compiler node: ' + str(k))
    if k not in HANDLED: reject(k + (' type outside slice' if k == 'Texp_array' else ''))
    for e in x.get('extra',[]):
        if e not in {'Tpat_constraint','Texp_constraint'}: reject(e)

def ordered(xs):
    if sum(not pure for _,pure in xs) > 1: reject('unspecified evaluation order')

def lit_value(raw):
    neg=raw.startswith('-'); r=raw.lstrip('-').replace('_','')
    v=int(r,16) if r.lower().startswith('0x') else int(r)
    return -v if neg else v

def lst(xs): return '[' + ', '.join(xs) + ']'
def q(s): return lean_module.lean_str(s)

class Translator:
    INT_LITERAL = r'-?[0-9]+'
    INT_SUFFIXES = ()
    NAME_MAX = 32
    # A size bound (not semantic): the number of translated top-level functions.
    FUNCTION_MAX = 64
    # A size bound (not semantic): the depth of a dumped function's JSON tree.
    AST_DEPTH = 150
    # Top-level names (the source name of a binding).
    TOP_NAME = '[a-z_][A-Za-z0-9_]*'
    """units: [(module name or None for the main unit, dumped tree)], dependencies
    first. entries: None (translate every top-level item of the main unit) or the
    main unit's function names whose reach set is translated (a slice)."""
    def __init__(self, tree, units=None, entries=None):
        self.units = units if units is not None else [(None, tree)]
        self.entries = entries
        self.unit = None
        self.slots = {}
        self.functions = {}
        self.aliases = {}
        self.paths = {}
        self.bound = set()
        self.reached = set()
        self.labels = {}
        self.exns = {'Not_found':[], 'Division_by_zero':[], 'Exit':[],
                     'Invalid_argument':[['string']], 'Failure':[['string']]}
    opaque=frozenset()
    lib=False
    def labels_of(self, k):
        return self.labels.get(k, [])
    def unlabel(self, x, head):
        """The positional arguments of a full application x. Labelled arguments
        (dump.ml "labels": ~l, ?l or "" per argument) are accepted only to a
        translated function whose parameters carry exactly these labels in this
        order (the Typedtree lists arguments in the callee's parameter order);
        optional or omitted arguments are rejected."""
        args=x['args']; labels=x.get('labels') or ['']*len(args)
        if not any(labels): return args
        if not self.lib: reject('labelled argument')
        for a,l in zip(args,labels):
            if l and (l.startswith('?') or a.get('k')=='Omitted'): reject('optional or omitted argument')
        target=self.resolve(head) if head.get('k')=='Texp_ident' else None
        if target is None: reject('labelled argument')
        want=self.labels_of(self.resolve_key(head))
        got=[l.removeprefix('~') if l else None for l in labels]
        if got!=want: reject('labelled argument order')
        return list(args)  # in the callee's parameter order
    def resolve_key(self, x):
        return self.chase(self.ident_key(x))
    def op_name(self, f):
        """The library operator an application head names (an OPS key), or None."""
        return f['path'].removeprefix('Stdlib.') if f['id'] is None and f['global'] and f['headname']=='Stdlib' else None
    def value_of(self, x):
        """A non-function top-level value an identifier names (library mode)."""
        return None
    def def_key(self, v): return self.key(v['pat']['id'])
    def slot(self, s):
        if s not in self.slots: self.slots[s] = len(self.slots)
        return self.slots[s]
    def key(self, i): return f'{self.unit}:{i}'
    def resolve(self, x):
        """The translated function an identifier names: (Lean name, arity), or None."""
        if x['id'] is None and x['global'] and x['headname']=='Stdlib': return None
        k=self.chase(self.ident_key(x))
        if k in self.functions:
            self.reached.add(k)
            return self.functions[k]
        return None
    def pat(self,p,irrefutable=False,handler=False,fnok=False):
        check_node(p)
        k = p['k']
        t = p.get('type')
        if handler and k == 'Tpat_any': return '.any'
        if handler and k != 'Tpat_construct': reject('exception handler pattern')
        if t == ['string'] and k == 'Tpat_any': return '.any'
        if not handler: typename(t, fnok, strok=fnok and k=='Tpat_var')
        if k == 'Tpat_any': return '.any'
        if k == 'Tpat_var':
            self.bound.add(self.key(p['id']))
            return f'(.var {self.slot(p["id"])})'
        if k == 'Tpat_tuple': return '(.tuple ' + lst([self.pat(x,irrefutable,fnok=fnok) for x in p['args']]) + ')'
        if k == 'Tpat_constant':
            if irrefutable: reject('refutable pattern')
            c=p['c']
            if c['k'] != 'Const_int': reject(c['k'])
            return f'(.int ({c["v"]}))'
        if k == 'Tpat_construct':
            if p['existential']: reject('existential constructor pattern')
            name=p['name']; args=p['args']
            if handler:
                self.exception(p)
                return f'(.exc {q(name)} {lst([self.pat(x) for x in args])})'
            if irrefutable and name != '()': reject('refutable pattern')
            simple={'[]':'.nil','None':'.none','()':'.unit','true':'(.bool true)','false':'(.bool false)'}
            if name in simple and not args: return simple[name]
            if name == 'Some' and len(args)==1: return '(.some ' + self.pat(args[0]) + ')'
            if name == '::' and len(args)==2: return '(.cons ' + ' '.join(self.pat(x) for x in args) + ')'
        reject(k)
    def exception(self,x):
        name=x['name']
        if name not in self.exns: reject('unsupported exception ' + name)
        path=x['path']
        if path not in {name,'Stdlib.'+name}: reject('exception identity path ' + path)
    def cases(self, cs, handler=False):
        out=[]; pure=True
        for c in cs:
            if c['continuation']: reject('effect continuation')
            p=self.pat(c['pat'],handler=handler)
            g,gp=self.expr(c['guard']) if c['guard'] else ('(.const (.bool true))',True)
            b,bp=self.expr(c['body'])
            pure &= gp and bp
            out.append(f'(.mk {p} {g} {b})')
        return lst(out),pure
    def expr(self,x,fnok=False):
        check_node(x)
        typename(x['type'], fnok and x['k'] in ('Texp_ident','Texp_tuple'), strok=fnok and x['k'] in ('Texp_ident','Texp_constant'))
        k=x['k']
        if k == 'Texp_ident':
            target=self.resolve(x)
            if target is not None:
                # A top-level function as a value: only as an argument, at full arity.
                if not fnok: reject('function value')
                if full_arrow(x['type'])!=target[1]: reject('function value arity')
                return f'(.const (.fn {q(target[0])}))',True
            if x['id'] is not None and self.key(x['id']) in self.bound:
                return f'(.var {self.slot(x["id"])})',True
            v=self.value_of(x)
            if v is not None: return v,True
            if x['id'] is not None:
                reject('identifier ' + x['path'])
            if x['global'] and x['headname']=='Stdlib':
                if x['path']=='Stdlib.max_int': return f'(.const (.int ({MAX})))',True
                if x['path']=='Stdlib.min_int': return f'(.const (.int ({MIN})))',True
            reject('identifier ' + x['path'])
        if k=='Texp_constant':
            c=x['c']
            if c['k']=='Const_string' and x['type']==['string'] and self.lib and fnok:
                msg=c['v']
                if any(not 32<=ord(ch)<=126 or ch in '\\"' for ch in msg): reject('string literal characters')
                return f'(.const (.message {q(msg)}))',True
            if c['k'] != 'Const_int': reject(c['k'])
            return f'(.const (.int ({c["v"]})))',True
        if k=='Texp_construct':
            args=[self.expr(a) for a in x['args']]; ordered(args)
            name=x['name']
            simple={'[]':'(.const (.list []))','None':'(.const .none)','()':'(.const .unit)',
                    'true':'(.const (.bool true))','false':'(.const (.bool false))'}
            if name in simple and not args: return simple[name],True
            if name=='Some' and len(args)==1: return '(.some '+args[0][0]+')',args[0][1]
            if name=='::' and len(args)==2: return '(.cons '+' '.join(a for a,_ in args)+')',all(b for _,b in args)
            reject('constructor ' + name)
        if k=='Texp_tuple':
            args=[self.expr(a,fnok) for a in x['args']]; ordered(args)
            return '(.tuple '+lst([a for a,_ in args])+')',all(b for _,b in args)
        if k=='Texp_apply':
            f=x['head']; check_node(f)
            if f.get('extra'): reject('application head extras')
            if f['k']!='Texp_ident': reject('application head')
            target=self.resolve(f)
            if target is not None and target[0] in self.opaque:
                # A designated never-returning callee (--opaque-raise): the whole
                # application raises an exception named after it, before or after
                # its arguments (they are not modelled: formatting values only).
                return f'(.raise {q(target[0])} [])',False
            es=self.unlabel(x,f)
            for a in es: check_node(a)
            name=self.op_name(f)
            if target is not None and target[0] in self.opaque:
                # A designated never-returning callee (--opaque-raise): the whole
                # application raises an exception named after it; its arguments
                # (formatting values) are not modelled.
                return f'(.raise {q(target[0])} [])',False
            if name in {'invalid_arg','failwith'}:
                if len(es)!=1 or es[0]['k']!='Texp_constant' or es[0]['c']['k']!='Const_string': reject('literal exception message')
                msg=es[0]['c']['v']
                if any(not 32<=ord(c)<=126 or c in '\\"' for c in msg): reject('exception message characters')
                cls='Invalid_argument' if name=='invalid_arg' else 'Failure'
                return f'(.raise {q(cls)} [(.const (.message {q(msg)}))])',False
            if name=='raise':
                if len(es)!=1 or es[0]['k']!='Texp_construct': reject('raise constructor')
                e=es[0]; self.exception(e)
                args=[]
                for a in e['args']:
                    if a['type']==['string']:
                        if a['k']!='Texp_constant' or a['c']['k']!='Const_string': reject('literal exception message')
                        msg=a['c']['v']
                        if any(not 32<=ord(c)<=126 or c in '\\"' for c in msg): reject('exception message characters')
                        args.append((f'(.const (.message {q(msg)}))',True))
                    else: args.append(self.expr(a))
                ordered(args)
                return f'(.raise {q(e["name"])} {lst([a for a,_ in args])})',False
            args=[self.expr(a,True) for a in es]
            if name not in {'&&','||'}: ordered(args)
            if target is not None:
                if len(args)!=target[1]: reject('application arity')
                return f'(.call {q(target[0])} {lst([a for a,_ in args])})',False
            if f['id'] is not None and name is None:
                # A function-typed parameter, applied at the full arity of its type.
                if self.key(f['id']) not in self.bound: reject('identifier ' + f['path'])
                if f['type'][0]!='arrow' or full_arrow(f['type'])!=len(args): reject('application arity')
                return f'(.callVal (.var {self.slot(f["id"])}) {lst([a for a,_ in args])})',False
            if name in {'&&','||'} and len(args)==2:
                return f'(.{"and" if name=="&&" else "or"} {args[0][0]} {args[1][0]})',all(b for _,b in args)
            if name not in OPS: reject('stdlib function ' + str(name or f['path']))
            op,arity,total=OPS[name]
            if len(args)!=arity: reject('application arity')
            if op in {'lt','le','gt','ge','min','max','compare'} and any(a['type']!=['int'] for a in es): reject('ordering type')
            if op in {'eq','ne'} and not all(ground(a['type']) for a in es): reject('equality type')
            if any(a['type'] and a['type'][0]=='arrow' for a in es): reject('function value')
            # Division by a nonzero literal never raises: total for the evaluation order.
            if op in LITERAL_DIV and es[1]['k']=='Texp_constant' and es[1]['c']['k']=='Const_int' and int(es[1]['c']['v'])!=0: total=True
            return f'(.prim .{op} {lst([a for a,_ in args])})',total and all(b for _,b in args)
        if k=='Texp_ifthenelse':
            c,cp=self.expr(x['cond']); a,ap=self.expr(x['yes'])
            b,bp=self.expr(x['no']) if x['no'] else ('(.const .unit)',True)
            return f'(.ite {c} {a} {b})',cp and ap and bp
        if k=='Texp_sequence':
            a,ap=self.expr(x['a']); b,bp=self.expr(x['b'])
            return f'(.seq {a} {b})',ap and bp
        if k=='Texp_let':
            if x['rec']: reject('local let rec')
            if len(x['bindings'])!=1: reject('parallel let')
            v=x['bindings'][0]; p=self.pat(v['pat'],True)
            a,ap=self.expr(v['expr']); b,bp=self.expr(x['body'])
            return f'(.letIn {p} {a} {b})',ap and bp
        if k in {'Texp_match','Texp_try'}:
            if x['effects']: reject('effect handlers')
            if x.get('partial'): reject('partial match')
            a,ap=self.expr(x['scrutinee']); cs,cp=self.cases(x['cases'],k=='Texp_try')
            return f'(.{"matchWith" if k=="Texp_match" else "tryWith"} {a} {cs})',ap and cp
        reject(k)
    def function(self,v):
        p=v['pat']; check_node(p)
        if p['k']!='Tpat_var': reject('top-level binding pattern')
        name,arity=self.functions[self.def_key(v)]
        self.bound=set()
        e=v['expr']; check_node(e)
        params=[]; types=[]
        for a in e['params']:
            if a.get('lname') and not self.lib: reject('labelled parameter')
            if a['label'] or (a.get('lname') or '').startswith('?'): reject('optional labelled parameter')
            if a['partial']: reject('partial parameter')
            if a['newtypes']: reject('newtype parameter')
            params.append(self.pat(a['pat'],True,fnok=True)); types.append(typename(a['pat']['type'],True,strok=a['pat']['k']=='Tpat_var'))
        b=e['body']
        if 'expr' in b: body,_=self.expr(b['expr'])
        else:
            if b['partial']: reject('partial function cases')
            if b['extra'] not in {None,'Texp_constraint'}: reject(str(b['extra']))
            self.bound.add(self.key(b['param']))
            cs,_=self.cases(b['cases'])
            params.append(f'(.var {self.slot(b["param"])})')
            t=e['type']
            for _ in e['params']: t=t[2]
            types.append(typename(t[1]))
            body=f'(.matchWith (.var {self.slot(b["param"])}) {cs})'
        t=e['type']
        labels=self.labels.get(self.def_key(v),[None]*arity)
        for i in range(arity):
            # a labelled parameter's arrow (dump.ml ty: [arrow, a, b, ~l]); full application only
            want='~'+labels[i] if i<len(labels) and labels[i] else ''
            if t[0]!='arrow' or (t[3] if len(t)>3 else '')!=want: reject('function signature')
            t=t[2]
        ret=typename(t)
        return f'{{ name := {q(name)}, params := {lst(params)}, types := {lst(types)}, ret := {ret}, body := {body} }}'
    # Registration: every top-level item of every unit, recursively through module
    # structures. A function is registered under its unit-qualified ident key and its
    # module path; an alias (`let f = M.g`) under its target; anything else is
    # untranslatable and rejected when translated or reached.
    def register(self, items, sliced, prefix, pathkeys, mainunit, inmod):
        if len(items)!=len(sliced): raise RuntimeError('sliced census does not match the structure')
        for item,it in zip(items,sliced):
            # The node is read from `items` (what the translator checks); `sliced`
            # carries the item's own census and, for a module, its sub-items' census.
            it={**it,'item':item}
            if item['k'] not in {'Tstr_exception','Tstr_module','Tstr_value'}:
                # Not translatable: an error only if a translated function reaches it
                # (a slice) or when the whole unit is translated.
                if item.get('k') not in KNOWN: raise RuntimeError('unclassified compiler node: '+str(item.get('k')))
                self.untranslatable.append((it, item['k'])); continue
            check_node(item)
            if item['k']=='Tstr_exception':
                if not mainunit or prefix: self.untranslatable.append((it, 'exception outside the main unit')); continue
                name=item['name']
                if name in RESERVED_EXNS or name in self.exns: reject('exception name identity')
                if item['args'] is None: reject('exception declaration form')
                for t in item['args']: typename(t)
                self.exns[name]=item['args']; self.exn_items.append(it)
                continue
            if item['k']=='Tstr_module':
                m=item['mod']
                if item['attributes']: reject('attributes on module')
                if item['id'] is None or m['k']!='Tmod_structure' or 'sub' not in it:
                    self.untranslatable.append((it, m['k'])); continue
                name=item['name']
                # Reachable as Outer.M.f from outside and as M.f (head M) from inside Outer.
                keys=[self.key(item['id'])] + [pk+'.'+name for pk in pathkeys]
                self.register(m['items'], it['sub'], prefix+name+'.', keys, mainunit, name)
                continue
            if item['k']!='Tstr_value':
                self.untranslatable.append((it, item['k'])); continue
            for v in item['bindings']:
                p=v['pat']; e=v['expr']
                if p['k']!='Tpat_var': self.untranslatable.append((it,'top-level binding pattern')); continue
                src=p['id'].rsplit('_',1)[0]
                if not (re.fullmatch(self.TOP_NAME,src) or OPNAME.fullmatch(src)) or src.startswith('lhl'):
                    reject('reserved or non-ASCII identifier')
                if len(src)>self.NAME_MAX: reject('identifier length')
                name=prefix+src
                k=self.key(p['id'])
                for pk in pathkeys: self.paths[pk+'.'+src]=k
                # An alias, possibly under a type constraint (`let x : t = M.y`: the
                # typer's coercion of an identifier to an equal type, no runtime effect).
                if e['k']=='Texp_ident' and all(x=='Texp_constraint' for x in e['extra']):
                    self.aliases[k]=self.ident_key(e); self.alias_items.append((it,k)); continue
                if e['k']!='Texp_function':
                    self.untranslatable.append((it,'top-level function required'+(f' (inside Tstr_module {inmod})' if inmod else ''))); continue
                if name in self.names: reject('duplicate top-level name')
                self.names.add(name)
                arity=len(e['params'])+('cases' in e['body'])
                if not 1<=arity<=16: reject('function arity bound')
                self.functions[k]=(name,arity); self.defs[k]=(self.unit,v,it)
                self.labels[k]=[(a['lname'].removeprefix('~') if a.get('lname') else None) for a in e['params']]+([None] if 'cases' in e['body'] else [])
    def after_register(self): pass
    def ident_key(self, x):
        if x['id'] is not None: return self.key(x['id'])
        if x['global']: return 'global:'+x['path']
        return self.key(x['head'])+x['path'][len(x['path'].split('.')[0]):]
    def chase(self, k):
        seen=set()
        while k not in seen:
            seen.add(k)
            if k in self.aliases: k=self.aliases[k]
            elif k in self.paths: k=self.paths[k]
            else: break
        return k
    def translate(self):
        self.untranslatable=[]; self.exn_items=[]; self.alias_items=[]; self.names=set(); self.defs={}
        main=self.units[-1][1]
        for unit,tree in self.units:
            if tree['attributes']: reject('attributes ' + ','.join(tree['attributes']))
            for c in tree['integers']:
                raw=c['raw']
                if c['suffix'] and c['suffix'] in self.INT_SUFFIXES: continue
                if c['suffix'] or not re.fullmatch(self.INT_LITERAL,raw): reject('decimal integer literal')
                if not MIN<=lit_value(raw)<=MAX: reject('integer literal range')
            self.unit=unit
            self.register(tree['items'], tree['sliced'], (unit+'.') if unit else '',
                          ['global:'+unit] if unit else [], unit is None, None)
        self.after_register()
        if self.entries is None:
            if len(self.units)!=1: raise RuntimeError('several units need --slice entries')
            if self.untranslatable: reject(self.untranslatable[0][1])
            for it,k in self.alias_items:
                if self.chase(k) not in self.functions: reject('top-level function required')
            order=list(self.defs)
            out={}
        else:
            order=[]; todo=[]; out={}
            for e in self.entries:
                ks=[k for k,(n,_) in self.functions.items() if n==e and k.startswith('None:')]
                if len(ks)!=1: reject('slice entry ' + e)
                todo.append(ks[0])
            while todo:
                k=todo.pop(0)
                if k in order: continue
                order.append(k)
                unit,v,_=self.defs[k]; self.unit=unit; self.reached=set()
                out[k]=self.function(v)
                todo += sorted(self.reached - set(order))
        if len(order)>self.FUNCTION_MAX: reject('function count bound')
        def size(x,depth=0):
            if depth>self.AST_DEPTH: reject('AST depth bound')
            if isinstance(x,dict): return 1+sum(size(v,depth+1) for v in x.values())
            if isinstance(x,list): return sum(size(v,depth+1) for v in x)
            return 0
        funcs=[]
        for k in order:
            unit,v,it=self.defs[k]
            if size(v)>2000 or len(json.dumps(v))>100000: reject('function size bound')
            self.unit=unit; self.reached=set()
            funcs.append(out[k] if k in out else self.function(v))
        if self.entries is None:
            census(main)
        else:
            # The census of exactly the translated items, plus the module wrappers.
            names=set()
            for k in order: names |= set(self.defs[k][2]['census'])
            for it in self.exn_items: names |= set(it['census'])
            census({'census':sorted(names)})
            self.census_names=sorted(names)
        return funcs


# ---- Library mode (--lib): units read from a build's .cmt files (dune), with
# identifiers resolved by the compiler's shapes (dump.ml `Lib`). A function is
# named `Unit.path.f` (dune's mangled unit name, e.g. Core__Time_ns.add) and keyed
# by its unit and uid; the main unit's slice entries are found by name. Accepted
# in this mode only:
# - a reached top-level binding inside a module under a signature constraint
#   (reached by uid; the constraint only hides names);
# - aliases whose target is a translated function or a whitelisted primitive;
# - non-function values that are an integer literal, or an alias of one;
# - primitives (`external`, Val_prim) from the PRIMS table, by primitive name;
# - designated opaque raises (--opaque-raise Unit.f): a never-returning function
#   whose applications are an exception named after it.
# Everything else a translated function reaches is rejected as before.
PRIMS = {
    '%addint':('add',2), '%subint':('sub',2), '%mulint':('mul',2), '%divint':('div',2),
    '%modint':('mod',2), '%negint':('neg',1),
    '%equal':('eq',2), '%notequal':('ne',2), '%lessthan':('lt',2), '%lessequal':('le',2),
    '%greaterthan':('gt',2), '%greaterequal':('ge',2), '%boolnot':('not',1),
    '%sequand':('&&',2), '%sequor':('||',2),
}
INT_ONLY = {'lt','le','gt','ge','add','sub','mul','div','mod','neg'}

class LibTranslator(Translator):
    lib=True
    def __init__(self, units, entries, opaque):
        super().__init__(None, units, entries)
        LIB_MODE[0]=True
        self.byuid = {}
        self.consts = {}
        self.prim_alias = {}
        self.opaque_names = set(opaque)
        self.opaque = frozenset()
    def lib_key(self, unit, uid): return f'uid:{unit}:{uid}'
    def def_key(self, v): return self.lib_key(self.unit, v['uid'])
    def register_lib(self):
        main=self.units[-1][0]
        for unit, tree in self.units:
            if tree['imm64_errors']: reject('Immediate64 rule: ' + '; '.join(tree['imm64_errors']))
            self.unit = unit
            # the main unit's functions are unprefixed, as in the default mode
            self.walk(unit, tree['items'], tree['sliced'], '' if unit==main else unit + '.')
        found = {n for n,_ in self.functions.values()} | set(self.consts_names)
        missing = self.opaque_names - found
        if missing: reject('opaque raise not found: ' + ','.join(sorted(missing)))
        self.opaque = frozenset(self.opaque_names)
    consts_names = ()
    def walk(self, unit, items, sliced, prefix):
        if len(items)!=len(sliced): raise RuntimeError('sliced census does not match the structure')
        for item, it in zip(items, sliced):
            it = {**it, 'item': item}
            if item['k']=='Tstr_module' and item['mod']['k'] in ('Tmod_structure','Tmod_constraint') and 'items' in item['mod'] and 'sub' in it:
                self.walk(unit, item['mod']['items'], it['sub'], prefix + str(item['name']) + '.')
                continue
            if item['k']!='Tstr_value': continue
            for v in item['bindings']:
                p=v['pat']; e=v['expr']
                if p['k']!='Tpat_var' or v['uid'] is None: continue
                src=p['id'].rsplit('_',1)[0]
                name=prefix+src
                k=self.lib_key(unit, v['uid'])
                self.byuid[k]=(name, v, it)
                if e['k']=='Texp_function':
                    arity=len(e['params'])+('cases' in e['body'])
                    if not 1<=arity<=16: continue
                    self.functions[k]=(name,arity); self.defs[k]=(unit,v,it)
                    self.labels[k]=[(a['lname'].removeprefix('~') if a.get('lname') else None) for a in e['params']]+([None] if 'cases' in e['body'] else [])
                elif e['k']=='Texp_ident' and not e['extra']:
                    t=e.get('target')
                    if isinstance(t,dict) and t.get('kind')=='binding': self.aliases[k]=self.lib_key(t['unit'], t['uid'])
                    elif isinstance(t,dict) and t.get('kind')=='primitive': self.prim_alias[k]=(t['prim'],t['arity'])
                elif e['k']=='Texp_constant' and e['c']['k']=='Const_int' and e['type']==['int'] and not e['extra']:
                    raw=[c['raw'] for c in it['integers']]
                    if raw!=[e['c']['v']] or any(c['suffix'] for c in it['integers']): continue
                    if not MIN<=int(e['c']['v'])<=MAX: continue
                    self.consts[k]=int(e['c']['v'])
    def ident_key(self, x):
        t=x.get('target')
        if isinstance(t,dict) and 'uid' in t and t.get('kind') in ('binding','unknown'):
            if x['id'] is not None and t.get('kind')=='unknown': return self.key(x['id'])
            return self.lib_key(t['unit'], t['uid'])
        if x['id'] is not None: return self.key(x['id'])
        return 'unresolved:'+x['path']
    def resolve(self, x):
        k=self.chase(self.ident_key(x))
        if k in self.functions:
            self.reached.add(k)
            return self.functions[k]
        return None
    def prim_of(self, x):
        """The primitive an identifier names, directly or through aliases."""
        t=x.get('target')
        if isinstance(t,dict) and t.get('kind')=='primitive': return (t['prim'],t['arity'])
        k=self.chase(self.ident_key(x))
        return self.prim_alias.get(k)
    def op_name(self, f):
        pr=self.prim_of(f)
        if pr is None: return None
        if pr[0] not in PRIMS: reject('primitive ' + pr[0])
        op,ar=PRIMS[pr[0]]
        if pr[1]!=ar: reject('primitive arity ' + pr[0])
        return {'add':'+','sub':'-','mul':'*','div':'/','mod':'\\#mod','neg':'~-','eq':'=','ne':'<>',
                'lt':'<','le':'<=','gt':'>','ge':'>=','not':'not','&&':'&&','||':'||'}[op]
    def value_of(self, x):
        k=self.chase(self.ident_key(x))
        if k in self.consts and x['type']==['int']:
            return f'(.const (.int ({self.consts[k]})))'
        return None
    def translate(self):
        self.untranslatable=[]; self.exn_items=[]; self.alias_items=[]; self.names=set(); self.defs={}
        self.register_lib()
        main_unit=self.units[-1][0]
        order=[]; todo=[]; out={}
        for e in self.entries:
            ks=[k for k,(n,_) in self.functions.items() if n==e and k.startswith(f'uid:{main_unit}:')]
            if len(ks)!=1: reject('slice entry ' + e)
            todo.append(ks[0])
        while todo:
            k=todo.pop(0)
            if k in order: continue
            order.append(k)
            unit,v,it=self.defs[k]; self.unit=unit; self.reached=set()
            if self.functions[k][0] in self.opaque:
                out[k]=None; continue
            if it['attributes']: reject('attributes ' + ','.join(it['attributes']))
            for c in it['integers']:
                if c['suffix'] or not re.fullmatch(r'-?[0-9]+',c['raw']): reject('decimal integer literal')
                if not MIN<=int(c['raw'])<=MAX: reject('integer literal range')
            name=self.functions[k][0]
            if name in self.opaque:
                out[k]=None; continue
            out[k]=self.function(v)
            todo += sorted(self.reached - set(order))
        if len(order)>64: reject('function count bound')
        names=set()
        for k in order:
            if out[k] is None: continue
            unit,v,it=self.defs[k]
            if len(json.dumps(v))>100000: reject('function size bound')
            names |= set(it['census'])
        census({'census':sorted(names)},lib=True)
        self.census_names=sorted(names)
        return [out[k] for k in order if out[k] is not None]

def census(tree, lib=False):
    """Every constructor the program writes, in both trees, of every variant
    declaration an accepted program can reach (dump.ml census_*; the set is
    checked by features_test.py), must be classified handled. A backstop after
    the translator: nothing classified rejected reaches an accepted translation,
    even where the translator reads only the elaborated type (annotations)."""
    for name in tree['census']:
        if name not in CLASSIFICATION: raise RuntimeError('unclassified census constructor: '+name)
        if lib and name in LIB_HANDLED: continue
        if CLASSIFICATION[name][0]!='handled': reject(name.rsplit('.',1)[1]+' ('+name+')')

def compile_units(files, includes, d):
    """Compile `files` (copied into d, in the given order) with the pinned strict flags;
    returns nothing, rejects on a compiler error."""
    inc=[]
    for i in includes:
        if not re.fullmatch(r'\+[a-z]+',i): reject('include directory form')
        inc += ['-I',i]
    for f in files:
        r=ocamltool.compiler([*ocamltool.PIN['flags'],*inc,'-bin-annot','-c',Path(f).name],d)
        if r.returncode:
            context = ' exception name identity' if 'extension constructor name' in r.stderr else ''
            reject('compiler check' + context + ': ' + ' '.join(r.stderr.split())[:600])

def parse(path):
    with tempfile.TemporaryDirectory() as d:
        src=Path(d)/'prog.ml'; src.write_bytes(Path(path).read_bytes())
        compile_units([src],[],d)
        return json.loads(ocamltool.dump(Path(d)/'prog.cmt',src))

def check_source(raw):
    if any(c>127 for c in raw): reject('non-ASCII source')
    if len(raw)>200000: reject('source size bound')

def parse_units(src, units, compile_list, includes):
    """--unit M=file.ml dependencies, then the main --src, all from one directory,
    compiled in --compile order (interfaces and implementations)."""
    with tempfile.TemporaryDirectory() as d:
        names=[Path(f).name for f in compile_list]
        for f in compile_list:
            if Path(f).name.startswith('lhl'): reject('reserved or non-ASCII identifier')
            raw=Path(f).read_bytes(); check_source(raw); (Path(d)/Path(f).name).write_bytes(raw)
        for f in [src]+[p for _,p in units]:
            if Path(f).name not in names: reject('translated unit not in --compile: '+f)
        compile_units([Path(d)/n for n in names],includes,d)
        out=[]
        for m,f in units+[(None,src)]:
            stem=Path(f).name[:-3]
            if m is not None and m!=stem[:1].upper()+stem[1:]: reject('unit name '+m)
            out.append((m,json.loads(ocamltool.dump(Path(d)/(stem+'.cmt'),Path(d)/Path(f).name))))
        return out

def lib_units(a, names, objdirs):
    units=[(u,json.loads(ocamltool.run_helper('--lib',u,*objdirs))) for u in names]
    # the opaque functions' uids, then a second dump that leaves their
    # applications' arguments out of the census (dump.ml opaque_app)
    T0=LibTranslator(units,a.slice.split(','),a.opaque_raise); T0.names=set(); T0.defs={}; T0.register_lib()
    ops=['--opaque='+k.split(':',1)[1].replace(':','.') for k,(n,_) in T0.functions.items() if n in T0.opaque]
    if ops: units=[(u,json.loads(ocamltool.run_helper('--lib',u,*objdirs,*ops))) for u in names]
    funcs=LibTranslator(units,a.slice.split(','),a.opaque_raise).translate()
    print(lean_module.render(a.module,names[-1],'ocaml2lhl.py',funcs,imports='OCaml.Semantics.Interp',opens='OCaml'))

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--src'); ap.add_argument('--module')
    ap.add_argument('--unit',action='append',default=[],help='M=file.ml: a dependency unit, translated as M.*')
    ap.add_argument('--compile',help='comma-separated files compiled in order (with --unit)')
    ap.add_argument('--include',action='append',default=[],help='+lib include directory')
    ap.add_argument('--slice',help='comma-separated main-unit functions: translate their reach set only')
    ap.add_argument('--extended',action='store_true',help='the extended slice (ocaml2lhl_ext.py, FEATURES.md)')
    ap.add_argument('--closures',action='store_true',help='with --extended: closures (Val.closure, FEATURES.md)')
    ap.add_argument('--adt',action='store_true',help='with --extended: algebraic data types and parameterised records (FEATURES.md)')
    ap.add_argument('--heap',action='store_true',help='with --extended --closures --adt: mutable records, refs, physical equality, exception values, top-level values (FEATURES.md)')
    ap.add_argument('--strings',action='store_true',help='with --extended --closures --adt --heap: strings, chars, bytes, mutable arrays, while/for loops (FEATURES.md)')
    ap.add_argument('--sort',action='store_true',help='with --strings: primitives as function values, incr/decr, local mutual recursion, array make/blit, string compare (FEATURES.md)')
    ap.add_argument('--intconv',action='store_true',help='with --sort: int32/int64/nativeint, integer formatting and parsing, the lexing engine, clz stubs (FEATURES.md)')
    ap.add_argument('--depth-limit',type=int,help='the program\'s call-depth bound (Program.depthLimit; the oracle runs at the same bound)')
    ap.add_argument('--hidden-arg',action='append',default=[],help='F:G1:G2 (with --extended): applications of F take an hidden argument built by the formatters G1, G2 (FEATURES.md)')
    ap.add_argument('--lib',action='append',default=[],help='library mode: Unit (a dune-mangled unit name) to translate from; repeat, dependencies first, the main unit last')
    ap.add_argument('--objdir',action='append',default=[],help='ROOT=OBJDIR: a build root and an object directory with the units\' .cmt files')
    ap.add_argument('--lib-src',help='library mode on one source file, compiled here as unit Prog (conformance)')
    ap.add_argument('--opaque-raise',action='append',default=[],help='Unit.f: a never-returning function whose applications are an exception named after it')
    for m in ('kinds','graph','census'): ap.add_argument('--'+m,action='store_true')
    a=ap.parse_args(); ocamltool.version()
    for m in ('kinds','graph','census'):
        if getattr(a,m):
            print(ocamltool.run_helper('--'+m,ocamltool.ROOT/'lib/ocaml/compiler-libs'),end=''); return
    if (a.lib_src or a.lib) and (a.extended or a.closures or a.hidden_arg or a.adt or a.heap or a.strings or a.sort or a.intconv or a.depth_limit is not None):
        ap.error('library mode (--lib, --lib-src) does not combine with the extended slice or --depth-limit')
    if a.lib_src:
        if not a.module or not a.slice: ap.error('--lib-src needs --module and --slice')
        try:
            raw=Path(a.lib_src).read_bytes(); check_source(raw)
            with tempfile.TemporaryDirectory() as d:
                (Path(d)/'prog.ml').write_bytes(raw)
                r=ocamltool.compiler([*ocamltool.PIN['flags'],'-bin-annot','-bin-annot-occurrences','-c','prog.ml'],d)
                if r.returncode: reject('compiler check: ' + ' '.join(r.stderr.split())[:600])
                lib=str(ocamltool.ROOT/'lib/ocaml')
                lib_units(a,['Prog'],[f'{d}={d}',f'{lib}={lib}'])
        except Reject as e:
            print('REJECT '+str(e),file=sys.stderr); sys.exit(3)
        return
    if a.lib:
        if not a.module or not a.slice or not a.objdir: ap.error('--lib needs --module, --slice and --objdir')
        try:
            lib_units(a,a.lib,a.objdir)
        except Reject as e:
            print('REJECT '+str(e),file=sys.stderr); sys.exit(3)
        return
    if not a.src or not a.module: ap.error('--src and --module required')
    try:
        entries=a.slice.split(',') if a.slice else None
        T=Translator
        if a.extended:
            import ocaml2lhl_ext
            T=ocaml2lhl_ext.ExtTranslator
            global census
            census=ocaml2lhl_ext.census_ext
            ocaml2lhl_ext.enable()
            ocaml2lhl_ext.CLOSURES=a.closures
            ocaml2lhl_ext.ADT=a.adt
            if a.heap and not (a.closures and a.adt): ap.error('--heap requires --closures and --adt')
            ocaml2lhl_ext.HEAP=a.heap
            if a.strings and not a.heap: ap.error('--strings requires --heap')
            ocaml2lhl_ext.STRINGS=a.strings
            if a.sort and not a.strings: ap.error('--sort requires --strings')
            ocaml2lhl_ext.SORT=a.sort
            if a.intconv and not a.sort: ap.error('--intconv requires --sort')
            ocaml2lhl_ext.INTCONV=a.intconv
            ocaml2lhl_ext.HIDDEN_ARGS={h.split(':')[0]: frozenset(h.split(':')[1:]) for h in a.hidden_arg}
        elif a.closures or a.hidden_arg or a.adt or a.heap or a.strings or a.sort or a.intconv: ap.error('--closures, --adt and --hidden-arg require --extended')
        if a.unit or a.compile or a.include:
            if not a.compile: ap.error('--compile required with --unit/--include')
            units=[tuple(u.split('=',1)) for u in a.unit]
            trees=parse_units(a.src,units,[str(Path(a.src).parent/f) for f in a.compile.split(',')],a.include)
            tr=T(None,trees,entries); funcs=tr.translate()
        else:
            raw=Path(a.src).read_bytes(); check_source(raw)
            tr=T(parse(a.src),None,entries); funcs=tr.translate()
        out=lean_module.render(a.module,Path(a.src).name,'ocaml2lhl.py',funcs,imports='OCaml.Semantics.Interp',opens='OCaml')
        if getattr(tr,'heap_inits',None):
            head='def program : Program := { funcs := ['
            i=out.index(head); j=out.index('] }\n',i)
            inits=', '.join(f'({lean_module.lean_str(n)}, {b})' for n,b in tr.heap_inits)
            out=out[:j]+f'], inits := [{inits}] }}\n'+out[j+4:]
        if a.depth_limit is not None:
            if not 1<=a.depth_limit<=2**22: ap.error('--depth-limit outside [1, 2^22]')
            head='def program : Program := { funcs := ['
            i=out.index(head); j=out.index('] }\n',i)
            out=out[:j]+f'], depthLimit := some {a.depth_limit} }}\n'+out[j+4:]
        print(out)
    except Reject as e:
        print('REJECT '+str(e),file=sys.stderr); sys.exit(3)
if __name__=='__main__': main()
