# Erlang

A first slice, with its own kernel-evaluable interpreter (not
`Core/`: Erlang has dynamic immutable terms, clause matching and exceptions,
not C++ value categories or undefined overflow).

| Part | Contents |
|---|---|
| `Semantics/` | `Value` (integers, floats as binary64 bits, atoms, tuples, nil/cons including improper lists, local funs, maps), `Float` (binary64 by exact rationals), `Syntax`, `Interp` |
| `Tests/` | interpreter tests, including `decide +kernel` evaluation |
| `Frontend/` | `erl2json.escript` (raw scanner and warning-checked compiler), `erl2lhl.py` (translator), `erltool.py` (pin and environment) |
| `Conformance/` | shared-driver hooks, independent Erlang printer/runner, 26 handwritten programs, 71 reasoned rejections, feature inventory check, 37 mutants |

## Slice

For the forms of OTP's gb_trees, gb_sets and queue: `try ... of ... catch ... end`
(Syntax `tryOf`), list comprehensions with one generator (`lc`), BIFs `error/2`,
`is_function/2`, `round/1`, library models `lists:reverse/2`, `lists:member/2`,
`lists:usort/1`, `lists:ukeysort/2` (position 1), the environment entry `math:log/1`
(`Program.mathLog`: proofs quantify over it; absent, a call is stuck), linking of lists,
orddict and ordsets functions translated from the installed sources (`--link`), and the
tuple form of `-compile({inline, ...})` and `-compile({no_auto_import, ...})`
(Frontend/FEATURES.md).

Attributes: module/export; accepted and ignored (no run-time meaning): -spec,
-type, -opaque, -export_type, -deprecated, -dialyzer, -doc, -moduledoc, and
-compile({inline, [F/A]}) (inlining preserves meaning). Their payloads are
not scanned (doc strings, maps, types) and never translated. Macros:
`-define(NAME, Body)` and `-define(NAME(P1, ..., Pk), Body)`, expanded by epp inside
the one `compile:file`; the translation reads the expanded abstract code. Body tokens
get the raw token checks; a failing body taints the macro, and a function using it is
rejected. Predefined macros: ?MODULE, ?LINE, ?FUNCTION_NAME, ?FUNCTION_ARITY only.
Predefined-name or redefined macros, `??`, other `-compile` options, `-callback`,
`-nominal` and every other attribute are rejected. Multi-clause functions identified by name/arity;
patterns: variables, wildcard `_`, integer/atom/nil literals, tuples, cons,
aliases, unary signs on integer literals. A repeated variable, or one already
bound in the enclosing scope, tests exact equality. Named underscore variables
are ordinary variables. Failed clause attempts discard partial bindings.
Bindings in a taken case clause flow out to the containing body; the compiler
rejects unsafe uses of variables not bound on all branches.

Expressions: integer/float/atom/nil literals, variables, tuple/cons construction,
`+ - * / div rem`, `band bor bxor bsl bsr bnot`, unary `+ -`, all comparison/equality
operators, `++`, `not and or xor andalso orelse`, local calls, `fun F/A` of a local
function, application `F(Args)` of a variable, map construction `#{K => V}` (keys
evaluate to integers or atoms, else STUCK; later associations win), match, case, if
and begin/end. Binding constructs (match/case/if/block) are allowed as body
expressions, RHSs of body matches, and as the one binding sibling among order-free
siblings that name none of its variables (macro bodies such as `{?STEP(S, T), [S0|S1]}`).

Values: a local fun is `fn "Name/Arity"`; applying a non-fun raises
`{badfun,F}`, a wrong argument count `{badarity,{F,Args}}`; a fun naming a function
outside the translation (named with `--opaque`) is STUCK when applied. Maps hold
integer/atom keys in term order; map patterns `#{K := P}` need literal keys.
`maps:get/2` raises `{badkey,K}` or `{badmap,M}`; `maps:get/3` returns the default
for a missing key. Floats are IEEE binary64 (the bit pattern); `+ - * /` compute the
exact rational result of the (integer-converted) operands and round once, to nearest
with ties to even; an infinite result, a zero divisor or an integer at or above
2^1024 after rounding raises `badarith`. `trunc/1` is exact. Comparisons of terms that
contain a float (where `==` and `=:=` differ, and signed zeros) and ordering
comparisons of terms that contain a fun (implementation-defined) are STUCK.

Bit operations: two's complement of infinite width. `X bsl N` with negative N is
`X bsr -N`; `bsr` rounds toward minus infinity; a nonzero X shifted left by
N >= 4194240 raises system_limit without computing; every result goes through the
integer cap check (system_limit at magnitude 2^4194240). Case/if/function clauses
have guards (semicolon alternatives of comma conjunctions); exceptions in a
guard fail that alternative, and only the atom `true` passes. Fuel exhaustion
and internal stuck states are not swallowed as guard failures.

BIFs: `length/1`, `hd/1`, `tl/1`, `element/2`, `tuple_size/1`, `abs/1`,
`min/2`, `max/2`, `is_integer/1`, `is_integer/3` (OTP 29: inclusive bounds,
`badarg` unless both bounds are integers), `is_number/1`, `is_atom/1`, `is_list/1`,
`is_tuple/1`, `is_boolean/1`, `is_map/1`, `is_float/1`, `trunc/1`, `error/1`,
`throw/1`, `exit/1`. Qualified
`erlang:` calls have the same whitelist. All except error/throw/exit are guard-safe.
`is_list` tests the outer list constructor, including improper lists; `length`
requires properness. Library entries: `lists:sublist/2`, `lists:nthtail/2`,
`lists:reverse/1`, `lists:duplicate/2`, `maps:get/2`, `maps:get/3`. Their error distinctions are tested on proper/improper lists:
`nthtail` and `sublist` fail with function_clause; reverse of a one-cons improper
list fails with function_clause, of a longer improper list with badarg.

Term ordering: number < atom < fun < tuple < map < nil < cons; maps compare size,
then keys, then values.
Atoms compare lexicographically; tuples compare arity first, then elements;
lists compare heads then general tails. Loose and exact equality coincide
because floats cannot enter the slice. Integer div truncates toward zero and
rem follows the dividend sign. `andalso`/`orelse` type-check only the left
operand; the right value is returned unchanged. A bad left operand raises
`error:{badarg,Value}`; strict boolean operators raise `error:badarg`.

## Frontend

    python3 Languages/Erlang/Frontend/erl2lhl.py --src P.erl --module T

`--slice f/1,g/2` translates only the reach set of the named functions (every
local function a static call in them names); the others are compiled, not
translated. The module is still compiled whole. A conformance program selects it
with a `% lhl-slice: f/1,g/2` line.

1. Raw source (UTF-8) is scanned with `erl_scan` preserving token text, before any
   compilation: reject non-ASCII tokens (comments and skipped doc payloads may hold
   any text), and all directives/attributes except module/export, -define, the
   inline-only -compile and the ignored ones (therefore includes, records, feature
   flags, imports, on_load, no_auto_import and parse transforms never run). Numeric
   spellings are decimal or Base#Digits, at most 1000 characters. Char/string
   literals, `??`, unsafe atom text and reserved `lhl_` names are rejected. A `#`
   token is accepted only before `{` (map syntax, checked on the abstract code);
   record syntax never reaches the compiler. Macros (`-define`, with or without
   parameters, overloaded by arity) are expanded by epp inside the one compile; their
   body tokens get the same raw checks, and a macro whose body fails one is tainted:
   using it rejects the using function. With `--slice`, the
   attribute and macro-definition checks still reject at once, while the token
   checks of each function form are recorded per function and reject only when
   that function is in the reach set. A module named like an OTP module is
   accepted only with `--slice`, only when not loaded (no output directory), and
   only for the byte-identical installed OTP source of that module.
2. Exactly one `compile:file(F,[binary,debug_info,warnings_as_errors,
   return_errors,return_warnings])`. Any warning or error rejects. The frontend
   consumes that binary's `beam_lib` abstract_code, not a second EPP parse.
3. Translation is fail-closed on node/context/call/operator kinds, plus the
   evaluation-order and call-graph rules below. The generated file attribute is
   accounted for; source-written file attributes were already rejected.

Deliberate rejections are exit 3 with one `REJECT <reason>` line. Internal
Python/Erlang errors, malformed tool output, missing/wrong pins and timeouts
are errors, never exit 3. `FEATURES.md` classifies 121 declaration-derived kinds,
including auxiliary tuple tags, attribute unions, type payload tags and unary/
binary operators. `features_test.py` checks exact inventory equality (not a
sample of accepted programs) and every rejection reason.

## Oracle and outcomes

OTP **29.1.1**, ERTS **17.1**, x86_64-pc-linux-gnu, wordsize 8, emulator **jit**;
source tag/commit/tarball/published SHA256 in `oracle.toml`. `$LEANSEM_ERLANG`
names the installation prefix (default: the prefix of `erl` on PATH, `<prefix>/bin/erl`);
erl/erlc/escript are
resolved under its `bin`. Identity checks read `OTP_VERSION` (otp_release alone
only says 29), and query ERTS/flavour/target/wordsize. OTP can also be built with
JIT disabled, but that configuration is not this pin.

Every tool runs under a timeout with an environment built from scratch (env -i
semantics), empty HOME, clean working directory, fixed LC_ALL/TZ, crash dumps
disabled and no inherited ERL_*/ERLC_* variables. `ERL_COMPILER_OPTIONS` is
**unset**, not empty: empty prints “Ignoring bad term” during compilation.
The environment placeholders in oracle.toml are filled only for HOME/PATH;
`<unset>` entries are absent. Fixed flags: +S 1:1 +SDcpu 1:1 +SDio 1.

Compile once per program (the same scan/compile pipeline), compile the trusted
`lhl_run` helper, then a fresh erl VM per case. Each case runs in a monitored
process with a 134,217,728-word max_heap_size safety net; its firing is a harness
**error**, never an outcome or a discarded resource result. Cases have a 20s
inner timer and 30s subprocess limit. Programs cannot call processes, I/O,
process dictionaries or harness APIs. Names beginning `lhl_` are reserved;
module names resolving to OTP modules are rejected before execution.

JSON arguments: integers (absolute value < 10^1000), proper lists, tuples
`{"t":[...]}`, atoms `{"a":"name"}`. Booleans/null/other objects are refused
before either side runs. Lists are at most 10,000 elements, depth at most 100.
The runner decodes the same tagged JSON itself. Atoms in programs AND arguments
must match `[a-z][A-Za-z0-9_@]*`, at most 255 ASCII characters. Quoted spellings
are allowed only if the atom value matches. Therefore no delimiter, control or
Unicode escaping is needed; atom construction at runtime is forbidden.

The two independent printers agree on:

- `OK <value>`; decimal integers, atoms `a:name` (including `a:true`/`a:false`),
  tuples `(a,b)` (empty `()`, singleton `(a)`), lists `[a,b]`, improper `[a,b|t]`.
- `EXC <class>:<reason-term>`: error/throw/exit and the same value grammar,
  e.g. `EXC error:a:function_clause`, `EXC error:(a:badmatch,2)`.
- `FUEL` only on Lean; discarded **only** against oracle `TIMEOUT`.
  `STUCK` is always a divergence. Heap kills/nonzero VM exits are errors.

## Limits

- **Integers:** sign-magnitude arbitrary precision with at most 65,535 64-bit
  limbs (4,194,240 bits). Arithmetic results with magnitude >= 2^4194240 raise
  error:system_limit. No wrap. Add/subtract/multiply and the bitwise operators check
  the normalized result; unary signs, abs, div/rem cannot grow magnitude beyond
  those operands. `pager_shapes.boundary` constructs the actual limit by tail-recursive
  square-and-multiply, then tests max positive/negative overflow, max cursor,
  max page size and a small modulus without rendering a million-digit result.
- **Recursion:** non-tail recursion is accepted: an Erlang process stack grows on
  its heap (no fixed depth; exhaustion is the harness's heap kill, an error), and
  the interpreter nests such frames within its structural fuel (FUEL, never a
  value). Tail positions are final clause-body expressions and final case/if/block
  branches; the Lean interpreter trampolines tail calls (including applications of
  a fun) rather than nesting frames.
  Library traversal depth is bounded by the list already supplied/constructed.
- **Work:** structural fuel 100,000 plus step budget 5,000,000. Each eval/call
  ticks, traversals charge cells/nodes, bignum operations charge limbs. Budgets
  are computation bounds, not semantic resource errors: a valid oracle value
  beyond budget is a loud FUEL divergence, not agreement. Extremely large
  rendering or deep values can exceed Lean's run timeout (also an error).
- **Evaluation order:** Erlang leaves sibling argument/operand/constructor order
  unspecified. The interpreter evaluates siblings left to right; when one raises,
  it evaluates the later ones too and requires each to return or raise the same
  exception (otherwise STUCK `evaluation order`), so the outcome is the same in
  every order. Several fallible siblings are admitted when each is order-free:
  binding-free integer operators, tuples, conses, map constructions, whitelisted
  (pure) BIFs, local calls and fun applications over variables and literals. All but
  one may be order-free when that one binds no variable the others name (it may
  hold bindings: a macro's begin/end block). Otherwise at most ONE child of any
  such node may be potentially failing or nonterminating. Safe children are vars/literals, constructors of safe values,
  signed integer literals. Other expressions count conservatively as unsafe;
  bind intermediates sequentially to disambiguate. Short-circuit boolean ops
  are ordered; guards are exempt because errors fail the guard and BIFs terminate.
- **Frontend resources:** source <=200,000 bytes, AST depth <=180, at most 64
  functions in a translation (a slice's reach set, at most 128), 32-character
  function names, arity <=32, 128 variable slots/function.

## Gaps

No strings/chars, bit syntax, map update, records, try/catch, closures (`fun () ->
... end`), remote funs, comprehensions, maybe, processes/messages, dynamic remote calls,
OTP APIs beyond the whitelist, float comparisons, conditional compilation or other
attributes. No generator, third-party suite or Sym/Mono proofs in this first
slice (the mutants are in `Conformance/mutants.py`). CI source-build installation
is wired with SHA256 checking and caching; it has not been run on a GitHub runner.

    ci/check.sh Erlang
    python3 tools/langdriver.py --lang Erlang --jobs 6 Languages/Erlang/Conformance/handwritten/*.erl
