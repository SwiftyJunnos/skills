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

"""Mutants of the Python slice for `tools/langmutate.py`: each is a deliberate
bug in the interpreter (`Semantics/Interp.lean`, `Semantics/Value.lean`) or the
frontend (`Frontend/py2lhl.py`), as (id, file relative to the repository, old
text, new text); `old` must occur exactly once in the file."""

I = "Languages/Python/Semantics/Interp.lean"
V = "Languages/Python/Semantics/Value.lean"
F = "Languages/Python/Frontend/py2lhl.py"

# (id, file, old, new)
MUTANTS = [
    ("index-no-negative", I, "let k := if z < 0 then z + n else z", "let k := z"),
    ("index-oob-clamps", I, "  else throwExn \"IndexError\"", "  else pure .none"),
    ("index-wrong-exn", I, "  else throwExn \"IndexError\"", "  else throwExn \"TypeError\""),
    ("slice-no-negative", I, "      let z := if z < 0 then z + n else z\n", "      let z := z\n"),
    # (Removing the clamp to [0, n] is an equivalent mutant: `drop`/`take` clamp.)
    ("slice-lo-default-end", I, "  let l := adjust xs.length lo 0", "  let l := adjust xs.length lo xs.length"),
    ("slice-hi-default-zero", I, "  let h := adjust xs.length hi xs.length", "  let h := adjust xs.length hi 0"),
    ("slice-shares-list", I, "  | .list a => do alloc (sliceList (← load a) lo hi)", "  | .list a => do store a (sliceList (← load a) lo hi); pure (.list a)"),
    ("bound-none-typeerror", I, "  | none | some .none => pure none", "  | none => pure none"),
    ("truthy-zero-true", I, "  | .int z => pure (z != 0)", "  | .int z => pure true"),
    ("truthy-empty-list-true", I, "  | .list a => do pure (!(← load a).isEmpty)", "  | .list a => pure true"),
    ("and-returns-bool", I, "      if ← truthy x then eval P n b else pure x", "      if ← truthy x then eval P n b else pure (.bool false)"),
    ("or-short-circuit-wrong", I, "      if ← truthy x then pure x else eval P n b", "      if ← truthy x then eval P n b else eval P n b"),
    ("bool-not-int", V, "  | .bool b => some (if b then 1 else 0)\n  | _ => Option.none", "  | _ => Option.none"),
    ("add-is-sub", I, "  | .add, some x, some y => pure (.int (x + y))", "  | .add, some x, some y => pure (.int (x - y))"),
    ("int-wraps-64", I, "  | .mul, some x, some y => pure (.int (x * y))", "  | .mul, some x, some y => pure (.int ((x * y) % 18446744073709551616))"),
    ("list-add-aliases", I, "    | .list p, .list q => do alloc ((← load p) ++ (← load q))", "    | .list p, .list q => do store p ((← load p) ++ (← load q)); pure (.list p)"),
    ("str-add-reversed", I, "    | .str s, .str t => pure (.str (s ++ t))", "    | .str s, .str t => pure (.str (t ++ s))"),
    ("repeat-negative-not-empty", I, "  if xs.isEmpty || n ≤ 0 then return []", "  if xs.isEmpty || n = 0 then return []"),
    ("repeat-no-ssize-check", I, "  if !fitsSsize n then throwExn \"OverflowError\"\n", ""),
    ("repeat-str-memoryerror", I, "throwExn (if isStr then \"OverflowError\" else \"MemoryError\")", "throwExn \"MemoryError\""),
    ("repeat-empty-checked-first", I, "  if !fitsSsize n then throwExn \"OverflowError\"\n  if xs.isEmpty || n ≤ 0 then return []", "  if xs.isEmpty || n ≤ 0 then return []\n  if !fitsSsize n then throwExn \"OverflowError\""),
    ("iadd-list-rebinds", I, "          store a ((← load a) ++ vs)", "          setLocal x (← alloc ((← load a) ++ vs))"),
    ("iadd-list-only-lists", I, "          let some vs ← elems? v | throwExn \"TypeError\"\n          store a", "          let .list b := v | throwExn \"TypeError\"\n          let vs ← load b\n          store a"),
    ("lt-list-shorter-greater", I, "    | _ + 1, [], _ :: _ => pure true\n    | _ + 1, _ :: _, [] => pure false\n    | m + 1, x :: xs, y :: ys => do\n        if ← eqv m x y then ltList", "    | _ + 1, [], _ :: _ => pure false\n    | _ + 1, _ :: _, [] => pure true\n    | m + 1, x :: xs, y :: ys => do\n        if ← eqv m x y then ltList"),
    ("lt-mixed-false", I, "      | .list p, .list q => do ltList n (← load p) (← load q)\n      | _, _ => throwExn \"TypeError\"", "      | .list p, .list q => do ltList n (← load p) (← load q)\n      | _, _ => pure false"),
    ("le-is-lt", I, "  | some x, some y, _, _ => pure (x ≤ y)", "  | some x, some y, _, _ => pure (x < y)"),
    ("eq-cross-type", I, "      | .tuple xs, .tuple ys => eqvList n xs ys", "      | .tuple xs, .tuple ys => eqvList n xs ys\n      | .tuple xs, .list q => do eqvList n xs (← load q)\n      | .list p, .tuple ys => do eqvList n (← load p) ys"),
    ("eq-none-zero", I, "      | .none, .none => pure true", "      | .none, .none => pure true\n      | .none, .int 0 => pure true"),
    ("is-list-structural", I, "  | .list p, .list q => pure (p == q)", "  | .list p, .list q => do pure ((← load p) == (← load q))"),
    ("min-last-of-equals", I, "  | m, x :: xs => do if ← lt fuel x m then minOf fuel x xs else minOf fuel m xs", "  | m, x :: xs => do if ← le fuel x m then minOf fuel x xs else minOf fuel m xs"),
    ("min-empty-typeerror", I, "      | some [] => throwExn \"ValueError\"", "      | some [] => throwExn \"TypeError\""),
    ("len-str-bytes", I, "  | .str s => pure (some (s.toList.map fun c => .str (String.singleton c)))", "  | .str s => pure (some (s.toUTF8.toList.map fun _ => .str \"\"))"),
    ("unpack-truncates", I, "      if vs.length != ts.length then throwExn \"ValueError\"", "      if vs.length < ts.length then throwExn \"ValueError\""),
    ("while-break-continues", I, "          | .brk => pure false\n          | .cont => pure true\n          | a => throw a\n        if r then exec P n (.while c body)", "          | .brk => pure true\n          | .cont => pure true\n          | a => throw a\n        if r then exec P n (.while c body)"),
    ("callee-sees-caller-locals", I, "          modify fun s => { s with locals := fn.params.zip vs, depth := d + 1 }", "          modify fun s => { s with locals := fn.params.zip vs ++ s.locals, depth := d + 1 }"),
    ("unbound-is-none", I, "  | none => throwExn \"UnboundLocalError\"", "  | none => pure .none"),
    ("arity-unchecked", I, "          if fn.params.length != vs.length then throwExn \"TypeError\"\n", ""),
    # Evaluation order and the evidence of every evaluated operand (review panel, finding F).
    ("bin-eval-order", I, "      let x ← eval P n a\n      let y ← eval P n b\n      evalBin op x y", "      let y ← eval P n b\n      let x ← eval P n a\n      evalBin op x y"),
    ("raise-args-skipped", I, "      let _ ← evalList P n args\n      throwExn cls", "      throwExn cls"),
    ("aug-eval-order", I, "      let old ← getLocal x\n      let v ← eval P n e\n      match old with", "      let v ← eval P n e\n      let old ← getLocal x\n      match old with"),
    ("callee-arity-extra-ok", I, "          if fn.params.length != vs.length then throwExn \"TypeError\"", "          if fn.params.length > vs.length then throwExn \"TypeError\""),
    ("isop-bool-ints", I, "  | .bool x, .bool y => pure (x == y)", "  | .bool x, .bool y => pure true"),
    # Call depth (finding J).
    ("no-depth-limit", I, "          if d ≥ callDepthLimit then throwExn \"RecursionError\"\n", ""),
    ("depth-not-restored", I, "          modify fun s => { s with locals := saved, depth := d }", "          modify fun s => { s with locals := saved }"),
    # Undecided outcomes must not hide divergences (finding D).
    ("const-out-of-fuel", I, "  | _ + 1, .const v => pure v", "  | _ + 1, .const v => match v with | .int 0 => throw .outOfFuel | _ => pure v"),
    ("index-oob-resource", I, "  else throwExn \"IndexError\"", "  else throw (.resource \"index\")"),
    ("min-empty-fuel", I, "      | some [] => throwExn \"ValueError\"", "      | some [] => throw .outOfFuel"),
    ("fe-ifexp-swapped", F, 'return f"(.ifExp {self.expr(e.test)} {self.expr(e.body)} {self.expr(e.orelse)})"', 'return f"(.ifExp {self.expr(e.test)} {self.expr(e.orelse)} {self.expr(e.body)})"'),
    ("fe-gt-is-ge", F, '"Gt": "gt", "GtE": "ge"', '"Gt": "ge", "GtE": "ge"'),
    # (fe-slots-params-only, dropping `+=` targets from the locals, only ever made
    # py2lhl crash with a KeyError: an infrastructure error, not a translation. Its
    # translation-level counterpart: `+=` writes the wrong slot.)
    ("fe-aug-wrong-slot", F, "return f\"(.augAdd {self.slots[s.target.id]} {self.expr(s.value)})\"", "return f\"(.augAdd 0 {self.expr(s.value)})\""),
]
