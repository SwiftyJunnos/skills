# OCaml divergences

No wrong-value divergence in the handwritten corpus; the call-depth one below was
found by review and fixed.

During construction, ints.ml initially rejected `mod`: frontend `REJECT stdlib
function \\#mod`, oracle not run by the driver. Cause: Path.name escapes the hash
on the resolved compiler primitive `#mod`. Fix: whitelist the actual pinned path,
confirmed by the 9 integer cases including negative division/mod and min_int/-1.

Call depth (found by review, fixed). Program: `let rec loop (n : int) : int =
if n = 0 then 7 else loop (n-1)` and `let f () : int = loop 256`, case `f ()`; also `tail [256]`,
`non_tail [256]` of a tail and a non-tail countdown. Outputs: ocamlopt `OK 7`
(`OK 256`), Lean `RESOURCE`. Cause: Lean declined at 256 nested calls, ocamlopt
had no such bound (it runs tail calls in constant stack and overflows only near
6x10^7 frames), and the frontend accepted the recursion. Fix: the bound is now
modelled on both sides; the oracle runs a depth-counted copy of the program and
prints `RESOURCE` at the call where Lean does (README, Limits). Now `f ()`,
`tail [256]` and `non_tail [256]` are `RESOURCE` on both sides and `tail [255]`
is `OK 7` on both (`handwritten/depth.ml`).

Annotations (found by review, fixed; no value divergence). Programs
`let f (x : _) : int = x + 1` and the same with `'a`, `'a. int -> int` or
`(int as 'a)` were accepted (agreeing, `f 3` = `OK 4`) although FEATURES.md
classifies Ptyp_any/var/poly/alias and Ttyp_any/var/poly/alias rejected. Cause:
dump.ml dropped written annotations and features_test.py never checked that
rejected kinds are rejected. Fix: the census (README, Limits) and its test;
`reject/type_*.ml`, `pat_open.ml`, `tuple_open.ml`. Closed (a plain tuple
pattern's flag) was found classified rejected yet used by every program; it is
handled, Open (`..`) is rejected.

FUEL against a completed value/exception is a divergence, discarded only against
oracle TIMEOUT. Code needing more depth/work must extend and test these limits.

Extended slice (construction): `Assert_failure` payloads first differed (oracle
`/tmp/tmpXXXX/prog.ml`, Lean `prog.ml`): the oracle's depth-instrumented copy recorded the
temporary path. Fix: dump.ml `instrument` records the base name, as the compiler does
for the original program run in its own directory. Array bounds messages: the oracle
printed Stdlib's "index out of bounds"; extended programs hide Invalid_argument messages
on both sides (`<hidden>`).

Closures (construction, fixed). Program `extended/closures.ml` (`skipping` with a local
`let rec loop`, called by `deep n`), cases `deep [254]`, `deep [255]`, `deep [-300]`:
ocamlopt `OK 254`, `OK 255`, `OK -300`, Lean `RESOURCE`. Cause: the oracle's
depth-counted copy (dump.ml `instrument`) counted only top-level bodies, while the
translator lifts local functions and lambdas to functions Lean calls with a frame each.
Fix: `instrument` counts every function expression in a body (Ast_mapper over the
body); now both sides agree (`deep [254]` RESOURCE on both, `deep [250]` OK). An
oracle-side mutant cannot be run by `tools/langmutate.py` (it mutates the copy's
frontend and Lean only), so this divergence is the evidence.
