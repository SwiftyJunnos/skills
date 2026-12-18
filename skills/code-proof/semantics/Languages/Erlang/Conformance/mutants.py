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

"""Construct-level evidence mutants (tools/langmutate.py); each must be killed by the
handwritten and rejection programs."""
MUTANTS = [
    # is_integer/3 bounds are inclusive (bounds.erl g [0,0,9], g [9,0,9]).
    ('is-integer3-strict', 'Languages/Erlang/Semantics/Interp.lean',
     'decide (lo ≤ z ∧ z ≤ hi)',
     'decide (lo < z ∧ z ≤ hi)'),
    # A non-integer bound is badarg (bounds.erl b [5,{"a":"x"},9]).
    ('is-integer3-badarg', 'Languages/Erlang/Semantics/Interp.lean',
     '| "is_integer/3", [_, _, _] => err "badarg"',
     '| "is_integer/3", [_, _, _] => pure (boolean false)'),
    # Sibling agreement: a raising sibling's exception is the outcome (siblings.erl).
    ('agree-stuck', 'Languages/Erlang/Semantics/Interp.lean',
     'if same then agree P n es c r else throw (.stuck "evaluation order")',
     'throw (.stuck "evaluation order")'),
    # The caller's locals are restored after a raising call (siblings.erl restore).
    ('agree-restore', 'Languages/Erlang/Semantics/Interp.lean',
     '''            modify fun s => {s with locals := saved}
            agree P n es c r; throw (.exc c r)''',
     '''            agree P n es c r; throw (.exc c r)'''),
    # A slice still enforces the raw token checks of the functions it translates
    # (reject/slice_raw.erl).
    ('slice-raw', 'Languages/Erlang/Frontend/erl2lhl.py',
     "if key in raw: raise Reject(f'{raw[key]} (in {key})' if entries is not None else raw[key])",
     "if key in raw and False: raise Reject(raw[key])"),
    # A slice translates every reached function (sliced.erl: helper/1).
    ('slice-reach', 'Languages/Erlang/Frontend/erl2lhl.py',
     'todo.extend(callees(self.funcs[f][4], set()))',
     'pass'),
    # Ignored attributes stay a closed list (reject/callback.erl).
    ('ignored-open', 'Languages/Erlang/Frontend/erl2json.escript',
     "false -> reject(io_lib:format(\"attribute ~p\",[Name]))",
     "false -> raw_forms(Fs, Mode, Defs, Acc)"),
    # Two's complement bitwise operators (bitops.erl, arith_rand.erl).
    ('land-negneg', 'Languages/Erlang/Semantics/Value.lean',
     '| .negSucc m, .negSucc n => .negSucc (m ||| n)',
     '| .negSucc m, .negSucc n => .negSucc (m &&& n)'),
    ('lor-posneg', 'Languages/Erlang/Semantics/Value.lean',
     '| .ofNat m, .negSucc n => .negSucc (ldiff n m)',
     '| .ofNat m, .negSucc n => .negSucc (ldiff m n)'),
    ('lxor-negneg', 'Languages/Erlang/Semantics/Value.lean',
     '| .negSucc m, .negSucc n => .ofNat (m ^^^ n)',
     '| .negSucc m, .negSucc n => .negSucc (m ^^^ n)'),
    # bsr of a negative number rounds toward minus infinity (bitops.erl op bsr -5 1).
    ('bsr-floor', 'Languages/Erlang/Semantics/Interp.lean',
     'else mkInt (x >>> n)',
     'else mkInt (Int.tdiv x (2 ^ n : Nat))'),
    # Zero shifted by any count is zero (bitops.erl op bsl 0 2^70).
    ('bsl-zero', 'Languages/Erlang/Semantics/Interp.lean',
     'else if x == 0 then pure (.int 0)',
     'else if false then pure (.int 0)'),
    # Floats round to nearest, ties to even (floats.erl conv 2^53+1, 2^53+3).
    ('float-ties', 'Languages/Erlang/Semantics/Float.lean',
     'if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q',
     'if 2 * r ≥ d then q + 1 else q'),
    # Subnormal results (floats.erl ar mul tiny half, div tiny 4).
    ('float-subnormal', 'Languages/Erlang/Semantics/Float.lean',
     'some (roundAt num den 1074)',
     'some 0'),
    # Overflow to infinity is badarith (floats.erl edge 970, ar mul huge huge).
    ('float-overflow', 'Languages/Erlang/Semantics/Float.lean',
     'if e > 1023 then none',
     'if e > 1024 then none'),
    # Maps: later associations win (maps_funs.erl mk b 2); map patterns need every key.
    ('map-later-wins', 'Languages/Erlang/Semantics/Value.lean',
     '| .eq => (k :: ks, v :: vs\')',
     '| .eq => (k\' :: ks, v\' :: vs\')'),
    ('map-pattern-keys', 'Languages/Erlang/Semantics/Interp.lean',
     '        let v ← mapFind k mks mvs\n',
     '        let v := (mapFind k mks mvs).getD .nil\n'),
    ('maps-get3-default', 'Languages/Erlang/Semantics/Interp.lean',
     'pure ((mapFind k ks vs).getD d)',
     'pure ((mapFind k ks vs).getD .nil)'),
    # Applying a fun: badarity on a count mismatch (maps_funs.erl ap2 1), badfun otherwise.
    ('apply-arity', 'Languages/Erlang/Semantics/Interp.lean',
     'if arity != args.length then throw',
     'if false then throw'),
    ('apply-badfun', 'Languages/Erlang/Semantics/Interp.lean',
     '| _ => errVal "badfun" f',
     '| _ => err "badarg"'),
    # One binding sibling only when the others name none of its variables
    # (reject/order_prebound.erl).
    ('lone-disjoint', 'Languages/Erlang/Frontend/erl2lhl.py',
     'return not (self.patvars(xs[i], set()) & names)',
     'return True'),
    # Floats keep their exact bit pattern from the compiler (floats.erl lits).
    ('float-literal-bits', 'Languages/Erlang/Frontend/erl2json.escript',
     '<<B:64>> = <<T/float>>, #{<<"fb">> => B}',
     '<<B0:64>> = <<T/float>>, B = B0 bxor 1, #{<<"fb">> => B}'),
    # try/catch: an unmatched catch clause re-raises the original exception (trycatch.erl t2 2).
    ('try-reraise', 'Languages/Erlang/Semantics/Interp.lean',
     '| none => throw (.exc c r)',
     '| none => throw (.exc "error" r)'),
    # try of-clauses: no match is try_clause (trycatch.erl t3 7).
    ('try-clause', 'Languages/Erlang/Semantics/Interp.lean',
     '(.tuple [.atom "try_clause", v])',
     '(.tuple [.atom "case_clause", v])'),
    # The catch clauses see the locals at try, not a raising callee's (trycatch.erl t8).
    ('try-locals', 'Languages/Erlang/Semantics/Interp.lean',
     '''            modify fun s => {s with locals := saved}
            match ← chooseOpt P n catchCs [.atom c, r] saved with''',
     '''            match ← chooseOpt P n catchCs [.atom c, r] (← get).locals with'''),
    # Comprehensions: a non-matching element is skipped (comprehensions.erl c3).
    ('lc-skip', 'Languages/Erlang/Semantics/Interp.lean',
     '          | none => lcLoop P n head pat fs env t',
     '          | none => errVal "badmatch" x'),
    # A non-boolean filter value is bad_filter (comprehensions.erl c2 bad).
    ('lc-bad-filter', 'Languages/Erlang/Semantics/Interp.lean',
     '      | v => errVal "bad_filter" v',
     '      | _ => pure false'),
    # Each element is matched in the locals at the comprehension (comprehensions.erl c1).
    ('lc-env', 'Languages/Erlang/Semantics/Interp.lean',
     '          match matchPat pat x env with',
     '          match matchPat pat x (← get).locals with'),
    # The library sorts keep the first of equal keys (stdlib_models.erl uk, linked.erl od).
    ('ukeysort-first', 'Languages/Erlang/Semantics/Interp.lean',
     '  | y :: ys => if (key x).compare (key y) == .lt then x :: y :: ys else y :: insertBy key x ys',
     '  | y :: ys => if (key x).compare (key y) != .gt then x :: y :: ys else y :: insertBy key x ys'),
    ('usort-dedup', 'Languages/Erlang/Semantics/Interp.lean',
     'def usortModel (l : List Val) : List Val := dedupBy id (sortBy id l)',
     'def usortModel (l : List Val) : List Val := sortBy id l'),
    # lists:member/2 on an improper tail is badarg (stdlib_models.erl mem rows end proper;
    # queue:member reaches it).
    ('member-found', 'Languages/Erlang/Semantics/Interp.lean',
     '      if x == h then pure (boolean true) else listMember x t',
     '      if x == h then listMember x t else listMember x t'),
    # lists:reverse/2 keeps the tail (stdlib_models.erl rev).
    ('reverse2-tail', 'Languages/Erlang/Semantics/Interp.lean',
     '      pure (r.foldr Val.cons t)',
     '      pure (r.foldr Val.cons .nil)'),
    # round/1 rounds halves away from zero (stdlib_models.erl rnd 0, 1).
    ('round-half', 'Languages/Erlang/Semantics/Float.lean',
     'let q : Int := ((2 * n + d) / (2 * d) : Nat)',
     'let q : Int := ((2 * n + d - 1) / (2 * d) : Nat)'),
    # is_function/2 with a negative arity is badarg (stdlib_models.erl isf 1 -1).
    ('is-function-neg', 'Languages/Erlang/Semantics/Interp.lean',
     '      if a < 0 then err "badarg"',
     '      if false then err "badarg"'),
    # error/2 raises its first argument whatever the second (stdlib_models.erl err2 3).
    ('error2-any', 'Languages/Erlang/Semantics/Interp.lean',
     '  | "error/2", [a, _] => throw (.exc "error" a)',
     '  | "error/2", [a, b] => if b.isList then throw (.exc "error" a) else err "badarg"'),
    # Linked functions are named mod:name/arity, local calls inside them too (linked.erl).
    ('link-prefix', 'Languages/Erlang/Frontend/erl2lhl.py',
     "                    ctor = 'call'\n                    key = self.prefix + key\n",
     "                    ctor = 'call'\n"),
    # -compile({no_auto_import, ...}): local functions before BIFs (inline_tuple.erl g).
    ('noauto-local-first', 'Languages/Erlang/Frontend/erl2lhl.py',
     '''                if key in self.funcs:
                    if guard: raise Reject('guard local call')''',
     '''                if key in self.funcs and key not in BIFS:
                    if guard: raise Reject('guard local call')'''),
]
