# OCaml

A first, monomorphic slice against native OCaml 5.5.1 on amd64:
63-bit wrapping int, bool, unit, int list, int option, tuples of these;
top-level functions (including mutual recursion), full positional applications,
if/sequence/let, exhaustive guarded matches, user exceptions with payloads and
try handlers. No project-specific code lives here.

`Semantics/` is an independent, structurally fuel-recursive Lean interpreter.
Core's overflow/UB and C++ value categories do not fit OCaml. `Tests/Interp.lean`
contains three kernel-computation checks. `Frontend/ocaml2lhl.py` drives an OCaml
compiler-libs Typedtree helper (`dump.ml`), built with the pinned compiler in
`<root>/lhl-cache` keyed by its source and compiler version. `FEATURES.md` and
`classification.json` classify the complete 405-constructor AST obtained by
program from the three installed interfaces.

## Commands

```
ci/check.sh OCaml
python3 Languages/OCaml/Frontend/ocaml2lhl.py --src file.ml --module T
python3 Languages/OCaml/Frontend/ocaml2lhl.py --src b.ml --module T --slice f \
    --unit A=a.ml --compile a.mli,a.ml,b.ml        # a slice over several units
python3 tools/langdriver.py --lang OCaml Languages/OCaml/Conformance/handwritten/*.ml
python3 Languages/OCaml/Frontend/ocaml2lhl.py --module T --slice f \
    --lib Base__Int --lib Main --objdir ROOT=ROOT/src/.lib.objs/byte ...  # library mode
```

Library mode (FEATURES.md "Library mode") translates from the `.cmt` files of a
dune build (compiled with `-bin-annot-occurrences`): identifiers resolve by compiler
shapes, with one generic rule for the 64-bit `Stdlib.Sys.Immediate64`; labelled
parameters, neutral optimisation attributes, pass-through strings, `%`-primitives and
opaque raises are accepted there only.

`LEANSEM_OCAML` names the installation ROOT (default: the root of `ocamlopt` on PATH,
`<root>/bin/ocamlopt`).
The compiler is version/config checked. Every subprocess uses exactly the
oracle.toml environment: pinned bin plus /usr/bin:/bin on PATH, LC_ALL=C,
TZ=UTC; OCAMLLIB, OCAMLRUNPARAM, OCAMLPARAM and OCAMLFIND_CONF are unset.
The same strict warning flags are used for frontend compilation and oracle
build. All compiler/oracle subprocesses have timeouts; compilation is in a fresh
directory and must succeed before the helper reads an Implementation cmt.

## Outcomes and case arguments

`OK v`: decimal int, lowercase bool, `()`, `[a,b]`, `None`, `Some(v)`, `(a,b)`.
`EXC Constructor` or `EXC Constructor(a,b)` preserves every payload; a literal
message is `sN:text` (ASCII length). User 3 and User 4 remain distinct.
Stdlib Invalid_argument/Failure messages are significant.
`RESOURCE`: the call-depth bound was reached (both sides, see Limits).

Case args: JSON integers/bools, arrays for int lists, null for None,
`{"some":3}`, `{"tuple":[1,2]}`, `{"unit":true}`. Both sides reject malformed
arguments rather than converting them. Function signatures come from the pinned
Typedtree; the oracle generates type-directed OCaml printers and literal calls
in a SEPARATE compilation unit, never opening the program module. Programs
cannot shadow the harness's Stdlib helpers. Top-level effects/modules and lhl
names are rejected. Markers MUST be two-line comments:

```
(* lhl-case: f [[0,1],1]
*)
(* expect-reject: reason
*)
```

## Limits and fail-closed policies

- int bounds: [-2^62,2^62-1]. Arithmetic wraps at 63 bits. Division/mod truncate
  toward zero; zero divisor raises Division_by_zero; min_int/-1 wraps. Literals
  checked on raw Parsetree strings, not converted Const_int: decimal only, no
  suffix/underscores; positive 2^62 rejected even though the compiler wraps it.
- Recursion: modelled on BOTH sides with one depth counter. A call made while 256
  user calls are active (every call counts, native tail calls too) ends the case
  with `RESOURCE` in Lean (`callDepthLimit`) and in the oracle, which compiles and
  runs a depth-counted copy of the program (`dump.ml --instrument`: each top-level
  body runs under `Lhl_depth.call`; `oracle.py` `CALL_DEPTH`; the original is still
  compiled first, strictly, for the signatures). `RESOURCE` is printed and the
  process exits, so no handler of the program sees it, as in Lean, where only
  `exc` is caught. Why not a static bound: a list walk's recursion depth follows its
  input, and the slice has no loops, so rejecting recursion would reject every list walk.
  Why 256: ocamlopt's native stack (1 GiB fiber stack, Stack_overflow at about
  6x10^7 frames) is far beyond it, so the oracle never overflows before the
  counter; function arity <=16, body <=2000 JSON nodes / 100000 JSON bytes, tree
  depth <=150 and <=64 functions keep 256 frames small. `handwritten/depth.ml`
  runs at the bound and one past it (tail, non-tail, mutual, function cases, a
  handler around the bound, an input-free `loop 256`); the `depth-limit` mutant
  (257 in Lean only) is killed. A proof about a call tree deeper than 256 must
  raise the bound on both sides.
- Fuel 100000 bounds evaluation depth; steps 5000000 bounds total work. Evaluation
  and calls tick; list primitives charge by length. FUEL is discarded ONLY when
  the oracle times out. Every other FUEL/resource mismatch is a divergence.
- Arguments/tuples/constructors have unspecified evaluation order. At most one
  operand may raise/diverge; all others must be syntactically total. User calls,
  div/mod/hd/tl/nth count as possibly failing. Explicit let/sequence enforces
  ordering. Interpreter evaluates operands right-to-left; short-circuit operators,
  guards and ordered control flow follow source order.
- Only irrefutable let/parameter patterns. Independent Partial checks for match,
  function cases and parameters. Try handlers can be partial (unmatched re-raise).
- Census: the helper lists every constructor the program writes, in the Parsetree
  and the Typedtree, of every variant declaration an accepted tree can reach that
  has a rejected constructor (type annotations included, which the translator
  otherwise reads only as their elaborated types); any constructor classified
  rejected is a `REJECT <name>`. So `(x : _)`, `'a`, `'a. t`, `(t as 'a)`, `M.(P)`
  and `(a, ..)` are rejected as FEATURES.md says. features_test.py derives that
  declaration set from the pinned interfaces and checks the census covers it.
- ALL attributes, including doc comments, rejected; warning/warnerror controls
  cannot bypass checks. Ident stamps preserve shadowing. ASCII source only.
- No duplicate top-level function names, exception rebinding, local exceptions,
  or user exceptions named like predefined/Stdlib exceptions.

## Gaps

Local functions/closures, partial application, function values beyond full-arity
top-level functions as arguments (FEATURES.md), polymorphism beyond pass-through type
variables, user variant/record types (type abbreviations are expanded), records,
functors/module aliases/signatures/opens, mutable refs/arrays, loops, strings beyond
literal printable ASCII exception messages, floats, bitwise/shifts, physical
equality, or/alias patterns, match-exception/effect handlers, labelled/optional
arguments, attributes. Ordering restricted to int; equality is structural.
Library entries are exactly those listed in FEATURES.md. No generator, broad mutant
suite, fetched third-party runner, or Sym/Mono proofs in this first slice. Two
evidence mutants: add changed to subtract (killed by ints.ml) and the depth bound
raised in Lean only (killed by depth.ml).
CI source installation is checksum verified and cached; not yet tested on an
actual GitHub runner.

## Extended slice

`ocaml2lhl.py --extended` (FEATURES.md, "Extended slice"): labelled arguments, enums,
or-patterns, primitives by name, shifts/bitwise, literal read-only int tables, assert,
lambda lifting, local opens, module aliases, hidden printf messages, optional parameters
with constant defaults and optional arguments, immutable records (as tuples), polymorphic
variants of constant tags in closed rows. Evidence:
`Conformance/extended/*.ml` (difftest, 8 programs, 97 cases),
`Conformance/extended_reject/` (27 rejection programs, `Conformance/extended_test.py`),
13 more mutants in `mutants.py` (the 3 for optional/records killed). `ci/check.sh` does not run
`extended_test.py`; run it directly.

Closures and per-program depth (`--closures`, `--depth-limit`, FEATURES.md): capturing
lambdas, local functions capturing function values, labelled partial applications
(`Val.closure`), and a program-level call-depth bound with the oracle counting to the
same bound. Evidence: `extended/closures.ml`, `extended/depth_limit.ml`, 5 rejection
programs, mutants closure-order, closure-post, lambda-caps, depth-program (all killed);
one construction divergence logged (DIVERGENCES.md).

Algebraic data types (`--adt`, FEATURES.md): parameterised variants with
tuple or inline-record arguments encoded as `.tuple (.ctor C :: args)` (no Lean change),
parameterised records, field access, simultaneous let, `%raise_notrace`, lists of any
element type as `.any`, match-chosen lambdas, primed names. Evidence: `extended/adts.ml`,
`extended/adts2.ml` (67 cases agree), 10 rejection programs, 8 mutants killed.


Strings, bytes, mutable arrays and loops (`--strings`, FEATURES.md):
`Val.str` byte strings, chars as ints, `Bytes` buffers and arrays as heap blocks (unwritten
bytes `Val.uninit`, buffers frozen by `Bytes.unsafe_to_string`: `Val.frozen`), `.whileLoop`,
`.forLoop`, and the program forms of Base's string.ml. Out-of-bounds unsafe accesses, reads of
unwritten bytes and accesses after `unsafe_to_string` are stuck runs (a proof of no stuck run
is a proof of memory safety of the unsafe primitives). Evidence: `extended/strings.ml`,
`extended/strings2.ml` (136 cases agree), 13 rejection programs, kernel checks in
`Tests/Interp.lean`, 23 mutants killed.

Integer conversions (`--intconv`, FEATURES.md): `int32`/`int64`/`nativeint`
as `.int` of their width, their primitives and literals, the runtime's integer formatting and
parsing (`.format`, `.parseInt`: parse_intnat transcribed), `caml_lex_engine` (`.lexEngine`),
`caml_blit_bytes`, Base's clz stubs, `Printf.sprintf` of one integer conversion and
`Scanf.sscanf "%x" Fn.id` (library models), and junk bytes for `Bytes.unsafe_to_string` of a
partly written buffer (`State.junk`). Evidence: `extended/intconv.ml`, `extended/lexing.ml`,
`extended/junk.ml`, `extended/intconv_forms.ml` (704 cases agree), 12 rejection programs,
kernel checks in `Tests/Interp.lean`, 24 mutants killed.
