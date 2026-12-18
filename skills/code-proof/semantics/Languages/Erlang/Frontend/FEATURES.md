# Erlang frontend feature classification

The full tuple-tag inventory (including nested auxiliary tags) is extracted
from the pinned `erl_parse.beam` type declarations by `erl2json.escript kinds`.
Unary/binary operators are the `unary_op`/`binary_op` declarations corresponding
to the installed `erl_parse.yrl`; attribute unions include type/opaque/nominal
and spec/callback, plus arbitrary attributes (`attribute:other`). Type payload
kinds are also listed. No inventory is sampled from handwritten programs.
`features_test.py` requires exact equality with these declarations and the
frontend classification, and checks every rejection program for its reason.

Handled tags are context-sensitive: patterns allow literals/variables/tuples/
cons/aliases, signed integer literals and map patterns `#{K := P}` with literal
integer/atom keys; guards allow only guard BIFs; calls are static and whitelisted,
local, or the application `F(Args)` of a variable; `fun F/A` must name a local
function (translated, or named untranslated with `--opaque`); map construction
`#{K => V}` is handled, map update is rejected; binding constructs occur in bodies,
RHSs of body matches, and as the one binding sibling of order-free siblings
(README, evaluation order). Unknown tags are rejected naming the tag. Compiler
errors/warnings are rejections, including the auxiliary error/warning forms.
`file`, `module` and `export` attributes are translated; `spec`, `type`, `opaque`,
`export_type` and (as `attribute:other`) `deprecated` and `dialyzer` are accepted and
ignored, as are `-doc`/`-moduledoc`, which never reach the abstract code, and
`-compile({inline, [F/A, ...]})` (inlining preserves meaning; every other compile
option is rejected). The raw scanner rejects every other source attribute before
compilation (README.md). `is_integer/3` (OTP 29) is a guard BIF.

Raw checks additionally reject non-ASCII tokens (non-ASCII text may occur only in
comments and in the skipped doc payloads), `??` stringification, predefined macros
other than ?MODULE/?LINE/?FUNCTION_NAME/?FUNCTION_ARITY, macros whose body fails a
raw check (when used), integer spellings other than decimal or Base#Digits
(Base 2..36) or longer than 1000 characters, digit separators, chars/strings,
unsafe atom text, record syntax, reserved lhl_ names and OTP module-name
collisions. Atom spelling must match `[a-z][A-Za-z0-9_@]*` (quoted spelling is
allowed if its value matches). Float literals are translated as the compiler's
exact binary64 bit pattern.

Comprehensions and try (the forms of OTP's gb_trees, gb_sets and queue): `[Head || Pat <- Gen, F1, ...]` with one
list generator first, a failure-free head (variables, literals and constructors of those)
and filters that are fun applications or local calls (never guard tests: their exceptions
propagate, a non-boolean value is `{bad_filter, V}`); `bad_generator` for a non-list or an
improper tail; non-matching elements are skipped; a comprehension restores the locals it
binds. `try Body [of Clauses] catch Class:Reason [when Guard] -> ... end` without `after`
and without a stack-trace variable, in body positions (like `case`); an unmatched catch
clause re-raises, an unmatched `of` clause is `{try_clause, V}`, exceptions of the `of`
and catch bodies are not caught. Bit-string generators, several generators, binary and map
comprehensions are rejected. `-compile({inline, [{F,A}]})` (tuple form) and
`-compile({no_auto_import, [F/A]})` are accepted (local functions are resolved before BIFs).
`--link mod:name/arity,...` translates functions of the installed lists, orddict and ordsets
sources (slice mode, verbatim) into the same program, named `mod:name/arity`; remote calls to
them become calls.

Call conversions and library surface: integer arithmetic, the bitwise operators
band/bor/bxor/bnot/bsl/bsr on arbitrary-precision two's complement integers, and
float `+ - * /` (binary64, round to nearest even; an infinite result raises
badarith). Comparisons of terms containing a float, and ordering comparisons of
terms containing a fun, are STUCK (outside the slice). Local calls resolve by name/arity;
BIF whitelist: length, hd, tl, element, tuple_size, abs, min, max, is_integer
(arity 1 and 3), is_number, is_atom, is_list, is_tuple, is_boolean, is_map, is_float,
trunc, error, throw, exit (arity 1 except element/min/max, arity 2), error/2, is_function/2,
round/1. Qualified erlang calls have the same whitelist. Library whitelist: lists:sublist/2,
lists:nthtail/2, lists:reverse/1, lists:duplicate/2, maps:get/2, maps:get/3, lists:reverse/2,
lists:member/2 (C BIFs, modelled), lists:usort/1 and lists:ukeysort/2 (position 1; library
models: proper lists of float- and fun-free keys, else stuck), math:log/1 (the environment:
`Program.mathLog`, stuck when absent). Every other
BIF, conversion, runtime atom construction and remote call is rejected naming
its function. Limits and evaluation-order checks are in
`README.md`. No AST node or conversion is silently approximated.

| Kind | Verdict | Reason |
|---|---|---|
| `attribute:behavior` | rejected | attribute:behavior outside slice |
| `attribute:behaviour` | rejected | attribute:behaviour outside slice |
| `attribute:callback` | rejected | attribute:callback outside slice |
| `attribute:compile` | handled | only {inline, [F/A]}: inlining preserves meaning |
| `attribute:export` | handled | context and static restrictions below |
| `attribute:export_type` | handled | accepted and ignored (no run-time meaning) |
| `attribute:file` | handled | context and static restrictions below |
| `attribute:import` | rejected | attribute:import outside slice |
| `attribute:import_record` | rejected | attribute:import_record outside slice |
| `attribute:module` | handled | context and static restrictions below |
| `attribute:native_record` | rejected | attribute:native_record outside slice |
| `attribute:nominal` | rejected | attribute:nominal outside slice |
| `attribute:opaque` | handled | accepted and ignored (no run-time meaning) |
| `attribute:other` | handled | only -deprecated and -dialyzer, accepted and ignored; others rejected by the raw scanner |
| `attribute:record` | rejected | attribute:record outside slice |
| `attribute:spec` | handled | accepted and ignored (no run-time meaning) |
| `attribute:type` | handled | accepted and ignored (no run-time meaning) |
| `binary:!` | rejected | binary:! outside slice |
| `binary:*` | handled | context and static restrictions below |
| `binary:+` | handled | context and static restrictions below |
| `binary:++` | handled | context and static restrictions below |
| `binary:-` | handled | context and static restrictions below |
| `binary:--` | rejected | binary:-- outside slice |
| `binary:/` | handled | context and static restrictions below |
| `binary:/=` | handled | context and static restrictions below |
| `binary:<` | handled | context and static restrictions below |
| `binary:=/=` | handled | context and static restrictions below |
| `binary:=:=` | handled | context and static restrictions below |
| `binary:=<` | handled | context and static restrictions below |
| `binary:==` | handled | context and static restrictions below |
| `binary:>` | handled | context and static restrictions below |
| `binary:>=` | handled | context and static restrictions below |
| `binary:and` | handled | context and static restrictions below |
| `binary:andalso` | handled | context and static restrictions below |
| `binary:band` | handled | context and static restrictions below |
| `binary:bor` | handled | context and static restrictions below |
| `binary:bsl` | handled | context and static restrictions below |
| `binary:bsr` | handled | context and static restrictions below |
| `binary:bxor` | handled | context and static restrictions below |
| `binary:div` | handled | context and static restrictions below |
| `binary:or` | handled | context and static restrictions below |
| `binary:orelse` | handled | context and static restrictions below |
| `binary:rem` | handled | context and static restrictions below |
| `binary:xor` | handled | context and static restrictions below |
| `node:ann_type` | rejected | node:ann_type outside slice |
| `node:atom` | handled | context and static restrictions below |
| `node:attribute` | handled | context and static restrictions below |
| `node:b_generate` | rejected | node:b_generate outside slice |
| `node:b_generate_strict` | rejected | node:b_generate_strict outside slice |
| `node:bc` | rejected | node:bc outside slice |
| `node:bin` | rejected | node:bin outside slice |
| `node:bin_element` | rejected | node:bin_element outside slice |
| `node:block` | handled | context and static restrictions below |
| `node:call` | handled | context and static restrictions below |
| `node:case` | handled | context and static restrictions below |
| `node:catch` | rejected | node:catch outside slice |
| `node:char` | rejected | node:char outside slice |
| `node:clause` | handled | context and static restrictions below |
| `node:clauses` | rejected | node:clauses outside slice |
| `node:cons` | handled | context and static restrictions below |
| `node:else` | rejected | node:else outside slice |
| `node:eof` | handled | context and static restrictions below |
| `node:error` | rejected | node:error outside slice |
| `node:float` | handled | context and static restrictions below |
| `node:fun` | handled | context and static restrictions below |
| `node:function` | handled | context and static restrictions below |
| `node:generate` | handled | context and static restrictions below |
| `node:generate_strict` | rejected | node:generate_strict outside slice |
| `node:if` | handled | context and static restrictions below |
| `node:integer` | handled | context and static restrictions below |
| `node:lc` | handled | context and static restrictions below |
| `node:m_generate` | rejected | node:m_generate outside slice |
| `node:m_generate_strict` | rejected | node:m_generate_strict outside slice |
| `node:map` | handled | context and static restrictions below |
| `node:map_field_assoc` | handled | context and static restrictions below |
| `node:map_field_exact` | handled | context and static restrictions below |
| `node:match` | handled | context and static restrictions below |
| `node:maybe` | rejected | node:maybe outside slice |
| `node:maybe_match` | rejected | node:maybe_match outside slice |
| `node:mc` | rejected | node:mc outside slice |
| `node:named_fun` | rejected | node:named_fun outside slice |
| `node:native_record` | rejected | node:native_record outside slice |
| `node:native_record_update` | rejected | node:native_record_update outside slice |
| `node:nil` | handled | context and static restrictions below |
| `node:ok` | rejected | node:ok outside slice |
| `node:op` | handled | context and static restrictions below |
| `node:receive` | rejected | node:receive outside slice |
| `node:record` | rejected | node:record outside slice |
| `node:record_field` | rejected | node:record_field outside slice |
| `node:record_index` | rejected | node:record_index outside slice |
| `node:remote` | handled | context and static restrictions below |
| `node:remote_type` | rejected | node:remote_type outside slice |
| `node:string` | rejected | node:string outside slice |
| `node:try` | handled | context and static restrictions below |
| `node:tuple` | handled | context and static restrictions below |
| `node:type` | rejected | node:type outside slice |
| `node:typed_record_field` | rejected | node:typed_record_field outside slice |
| `node:unit` | rejected | node:unit outside slice |
| `node:user_type` | rejected | node:user_type outside slice |
| `node:var` | handled | context and static restrictions below |
| `node:warning` | rejected | node:warning outside slice |
| `node:zip` | rejected | node:zip outside slice |
| `type:any` | rejected | type:any outside slice |
| `type:binary` | rejected | type:binary outside slice |
| `type:bounded_fun` | rejected | type:bounded_fun outside slice |
| `type:constraint` | rejected | type:constraint outside slice |
| `type:field_type` | rejected | type:field_type outside slice |
| `type:fun` | rejected | type:fun outside slice |
| `type:map` | rejected | type:map outside slice |
| `type:map_field_assoc` | rejected | type:map_field_assoc outside slice |
| `type:map_field_exact` | rejected | type:map_field_exact outside slice |
| `type:nil` | rejected | type:nil outside slice |
| `type:product` | rejected | type:product outside slice |
| `type:range` | rejected | type:range outside slice |
| `type:record` | rejected | type:record outside slice |
| `type:tuple` | rejected | type:tuple outside slice |
| `type:union` | rejected | type:union outside slice |
| `unary:+` | handled | context and static restrictions below |
| `unary:-` | handled | context and static restrictions below |
| `unary:bnot` | handled | context and static restrictions below |
| `unary:not` | handled | context and static restrictions below |
