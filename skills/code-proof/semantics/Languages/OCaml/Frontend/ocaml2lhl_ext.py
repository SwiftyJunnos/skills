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

"""The extended OCaml slice (`ocaml2lhl.py --extended`): a subclass of the base translator.
Without --extended nothing here runs, so the base policy and its tests are unchanged.

Accepted in addition (each fail-closed, FEATURES.md "Extended slice"):
- labelled parameters and arguments (`~y`, `~y:e`), matched to the callee's parameters by
  label, in the callee's order; optional parameters stay rejected;
- enums: variant types all of whose constructors are constant (`.ctor`, `Ty.enum`),
  constructor expressions and patterns, or-patterns of constants/constructors, `=` on them;
- `lsl`/`lsr` with a literal amount in [0, 62], `land`, `lor` on int;
- literal int arrays `[| ... |]` (only as the argument of an `%identity` external into an
  array/iarray type, i.e. never mutated) and `%array_safe_get` reads;
- `assert e` (Assert_failure with the source location of the assert expression);
- exception handlers binding an unused variable (`with _exn ->`);
- identifiers resolved by primitive: any external whose primitive is in PRIMS, whatever
  its path (the frontend reads the compiler's own val_kind);
- top-level values: a literal int/array or a call of a translated function on literals,
  translated as a 0-ary function evaluated at each use (pure, no effects in the slice);
- top-level `let t = <literal array> in fun ... ->` (a closure over a literal array),
  translated with the array substituted;
- local non-recursive and recursive function definitions whose free variables are
  immutable values of the enclosing function: lambda-lifted to top-level functions that
  take those variables as extra leading parameters, called only at full arity;
- closed lambdas `(fun ~a ~b -> e)` as a function-value argument;
- local `let open M in e` of a module path;
- the printf raises `invalid_argf fmt args... ()` / `failwithf fmt args... ()` where
  invalid_argf/failwithf are Base's definitions (`ksprintf (fun s () -> invalid_arg s)`):
  translated as `raise Invalid_argument <hidden>` / `raise Failure <hidden>`; the message
  is not modelled (the oracle prints no message for these), and `sprintf`/`to_string`
  arguments are hidden strings;
- the alias `let f = Stdlib.Printf.ksprintf`... is not translated (only reached through
  the printf raise above).
"""
import json
import re
import sys
base = sys.modules['__main__'] if hasattr(sys.modules.get('__main__'), 'Translator') else __import__('ocaml2lhl')
reject, lst, q, ground = base.reject, base.lst, base.q, base.ground
# Evaluation order (extended slice): the pinned ocamlopt 5.5.1 (native, amd64, no flambda)
# evaluates the arguments of an application, a primitive and a tuple right to left, as
# the interpreter does (`evalList`); extended/labels.ml and asserts.ml pin it on the oracle for
# primitives, tuples, user calls, labelled calls and constructors with several raising
# operands. So several possibly-raising operands are accepted; the order is fixed by the
# pin, not unspecified. A semantics change of the compiler would show in that program.
def ordered(xs): pass
def check_node(x):
    # --heap: a locally abstract type (`fun (type a) () -> ...`, Texp_newtype) is type-level only.
    if HEAP and 'Texp_newtype' in (x.get('extra') or []):
        x = dict(x, extra=[e for e in x['extra'] if e != 'Texp_newtype'])
    return base.check_node(x)

# External primitives the extended slice models (by primitive name, not by path).
PRIMS = {
    '%addint': ('add', 2, True), '%subint': ('sub', 2, True), '%mulint': ('mul', 2, True),
    '%divint': ('div', 2, False), '%modint': ('mod', 2, False), '%negint': ('neg', 1, True),
    '%equal': ('eq', 2, True), '%notequal': ('ne', 2, True), '%lessthan': ('lt', 2, True),
    '%lessequal': ('le', 2, True), '%greaterthan': ('gt', 2, True), '%greaterequal': ('ge', 2, True),
    '%boolnot': ('not', 1, True), '%lslint': ('lsl', 2, True), '%lsrint': ('lsr', 2, True),
    '%andint': ('land', 2, True), '%orint': ('lor', 2, True), '%array_safe_get': ('get', 2, False),
    '%identity': ('ident', 1, True), '%sequand': ('and', 2, True), '%sequor': ('or', 2, True),
    '%field0': ('fst', 1, True), '%field1': ('snd', 1, True), '%ignore': ('ignore', 1, True),
    '%raise': ('raise', 1, False),
    # raise_notrace: raise without recording a backtrace (the slice models no backtrace).
    '%raise_notrace': ('raise', 1, False),
}
EXT_HANDLED = base.HANDLED | {'Texp_record', 'Tpat_record', 'Optional', 'Tparam_optional_default',
                              'Texp_assert', 'Texp_array', 'Tpat_or', 'Texp_struct_item',
                              'Tstr_type', 'Tstr_primitive', 'Tstr_open', 'Tmod_ident',
                              'Labelled', 'Ttype_variant', 'Ttype_abstract', 'Tstr_include',
                              'Texp_variant', 'Tpat_variant', 'Texp_field',
                              # --heap only (rejected below without it)
                              'Texp_setfield', 'Tpat_alias', 'Tpat_exception',
                              # --strings only (rejected below without it)
                              'Texp_while', 'Texp_for', 'Const_char'}
# Census names the extended slice accepts in addition (all other rejected rows stay).
EXT_CENSUS = {
    'asttypes.arg_label.Labelled', 'typedtree.expression_desc.Texp_assert',
    'parsetree.expression_desc.Pexp_assert', 'typedtree.expression_desc.Texp_array',
    'parsetree.expression_desc.Pexp_array', 'typedtree.pattern_desc.Tpat_or',
    'parsetree.pattern_desc.Ppat_or', 'typedtree.expression_desc.Texp_struct_item',
    'parsetree.expression_desc.Pexp_struct_item', 'typedtree.structure_item_desc.Tstr_open',
    'parsetree.structure_item_desc.Pstr_open', 'typedtree.module_expr_desc.Tmod_ident',
    'parsetree.module_expr_desc.Pmod_ident', 'typedtree.structure_item_desc.Tstr_type',
    'parsetree.structure_item_desc.Pstr_type', 'typedtree.structure_item_desc.Tstr_primitive',
    'parsetree.structure_item_desc.Pstr_primitive', 'parsetree.core_type_desc.Ptyp_any',
    'typedtree.core_type_desc.Ttyp_any', 'parsetree.constant_desc.Pconst_string',
    'asttypes.constant.Const_string',
    # Char constants occur in the Typedtree of a format literal (`%%` is lowered to a
    # Char_literal); the translator itself rejects every char constant it would
    # translate (Texp_constant accepts Const_int and, extended, Const_string only), and
    # format literals are never translated (printf raise).
    'asttypes.constant.Const_char',
    # Optional parameters and arguments (constant defaults only), immutable records
    # (construction without `with`, patterns), record type declarations.
    'asttypes.arg_label.Optional', 'typedtree.function_param_kind.Tparam_optional_default',
    'typedtree.expression_desc.Texp_record', 'parsetree.expression_desc.Pexp_record',
    'typedtree.pattern_desc.Tpat_record', 'parsetree.pattern_desc.Ppat_record',
    'typedtree.record_label_definition.Overridden', 'typedtree.type_kind.Ttype_record',
    'parsetree.type_kind.Ptype_record', 'asttypes.closed_flag.Closed', 'asttypes.closed_flag.Open',
    'asttypes.mutable_flag.Immutable',
    # Polymorphic variants of constant tags in a closed row (`A, never `A e): expressions
    # and patterns only; type annotations ([ `A | `B ], Ptyp/Ttyp_variant) stay rejected.
    'typedtree.expression_desc.Texp_variant', 'parsetree.expression_desc.Pexp_variant',
    'typedtree.pattern_desc.Tpat_variant', 'parsetree.pattern_desc.Ppat_variant',
}
# Census names --adt accepts in addition: type parameters and variables in declarations and
# annotations (Ptyp/Ttyp_var: the translator reads only elaborated types, a variable is
# `.any`), constructor arguments (tuple and inline record) in declarations.
ADT_CENSUS = {'typedtree.core_type_desc.Ttyp_var', 'parsetree.core_type_desc.Ptyp_var',
              'typedtree.expression_desc.Texp_field', 'parsetree.expression_desc.Pexp_field'}
PRINTF = {'invalid_argf': 'Invalid_argument', 'failwithf': 'Failure'}
# --closures (with --extended): capturing lambdas, local functions capturing function
# values, labelled partial applications (Val.closure). Off: those stay rejected.
CLOSURES = False
# --hidden-arg F:G1:G2... (with --extended): each full application of the one-parameter
# top-level function F takes its argument as an hidden value (`.const .hidden`, admitted by
# F's type-variable parameter) instead of translating it; the argument must be a formatting
# value: constants, variables, tuples, list constructors and full applications of the
# designated formatters G1, G2... (functions whose real counterparts are total and pure,
# e.g. Base's `Sexp.message`, `sexp_of_int`: a reviewed contract, TRUST), so evaluating it
# can neither raise nor diverge nor change state and dropping it changes no outcome.
HIDDEN_ARGS = {}
# --adt (with --extended; Base's map.ml): algebraic data types. A variant type (any
# parameters, regular representation, no GADT constructor, no mutable inline field) with
# constructors carrying arguments: a constant constructor `C` is `.ctor "C"` (as in an enum),
# a constructor with arguments `C (a, b)` or with an inline record `C { f1; f2 }` is the
# tuple `.tuple [.ctor "C", a, b]` / `.tuple [.ctor "C", f1, f2]` (inline fields in
# declaration = block order). The type is `.any` (OCaml's typing fixes it). Constructor
# expressions evaluate their arguments right to left (the pinned compiler, as for tuples and
# records), patterns match the constructor then its arguments. Also parameterised immutable
# records. Rejected: `=`/`<>` on such values (a function inside raises at run time), binding
# an inline record as a whole, inline record update, GADTs, unboxed and extensible types.
ADT = False
# --heap (with --extended --closures --adt; Core's Doubly_linked and Union_find): mutable state. A record type
# with a mutable field (regular representation; Stdlib's `'a ref` is one) is a heap block:
# its value is a location (`Val.loc`), construction allocates (`.alloc`, fields right to
# left), `e.f` reads (`.field`), `e.f <- v` writes (`.setField`, v then e), `ref`/`!`/`:=`
# (%makemutable, %field0, %setfield0) are the one-field case. `let rec x = { ... }` with
# fields that are variables or constants allocates first (`.allocRec`). `==`/`!=` (%eq,
# %noteq) on heap blocks and immediate types only (`.physEq`). `p as x` (`.alias`).
# Exceptions as values: a handler or `exception x` case may bind the exception, `raise x`
# re-raises it (`.raiseVal`); `match e with ... | exception p -> ...` (`.matchExc`).
# Top-level non-function values are evaluated once, in source order, when the program
# starts (`Program.inits`, `.global`), not at each use. Off: all of these stay rejected.
HEAP = False
HEAP_CENSUS = {'typedtree.expression_desc.Texp_setfield', 'parsetree.expression_desc.Pexp_setfield',
               'asttypes.mutable_flag.Mutable', 'typedtree.pattern_desc.Tpat_alias',
               'parsetree.pattern_desc.Ppat_alias', 'typedtree.pattern_desc.Tpat_exception',
               'parsetree.pattern_desc.Ppat_exception', 'typedtree.exp_extra.Texp_newtype',
               'parsetree.expression_desc.Pexp_newtype', 'parsetree.function_param_desc.Pparam_newtype'}
IMMEDIATE = (['int'], ['bool'], ['unit'])
# --strings (with --extended --closures --adt --heap; Base's string.ml): strings as byte
# sequences (`Val.str`), chars as immediate ints in [0, 256) (`Ty.char`), mutable byte buffers
# (`Bytes`) and arrays as heap blocks, `while` and `for` loops. String literals are `.str`
# (any bytes), char constants `.int c` in expressions and patterns (ranges `'a'..'z'` are the
# typer's or-patterns of constants). The primitives below by name; `Bytes.unsafe_to_string`
# freezes its buffer (any later access is stuck). Arrays of any element type are heap blocks
# (`.any`), read by `%array_safe_get` (`.get`, also on literal tables), `%array_unsafe_get`,
# written by `%array_safe_set`/`%array_unsafe_set`. Attributes that change no result on the
# pinned compiler ([@nontail], [@tail_mod_cons], [@tailcall], [@local never],
# [@specialise never]: dump.ml `soft`). Off: all of these stay rejected.
STRINGS = False
STRING_PRIMS = {
    '%string_length': ('strLength', 1, True), '%string_safe_get': ('strGet', 2, False),
    '%string_unsafe_get': ('strUnsafeGet', 2, False), 'caml_create_bytes': ('bytesCreate', 1, False),
    '%bytes_length': ('bytesLength', 1, True), '%bytes_safe_get': ('bytesGet', 2, False),
    '%bytes_unsafe_get': ('bytesUnsafeGet', 2, False), '%bytes_safe_set': ('bytesSet', 3, False),
    '%bytes_unsafe_set': ('bytesUnsafeSet', 3, False), 'caml_blit_string': ('blitString', 5, False),
    '%bytes_to_string': ('bytesToString', 1, False), 'caml_make_vect': ('makeVect', 2, False),
    '%array_length': ('arrLength', 1, True), '%array_unsafe_get': ('arrUnsafeGet', 2, False),
    '%array_unsafe_set': ('arrUnsafeSet', 3, False), '%array_safe_set': ('arrSet', 3, False),
    # `compare` on ints and chars (caml_int_compare: -1/0/1), and Base's Bool0.select
    # (`caml_csel_value b x y`: x if b else y, every argument evaluated).
    '%compare': ('compare', 2, True), 'caml_csel_value': ('select', 3, True),
}
# --sort (with --strings; Base's binary_search.ml and array.ml sorting):
# a primitive used as a function value (`~get:Array.get`, `~length`) is the closed wrapper
# function the compiler eta-expands it to (named by the primitive, `%array_safe_get/2`;
# SORT_ETA lists the primitives admitted, all of whose results depend on the values only);
# `incr r`/`decr r` (%incr/%decr) on a variable; local mutual recursion `let rec f = fun ..
# and g = fun .. in` (each lambda-lifted over the group's captured variables);
# `caml_array_make` (Stdlib's Array.make: the runtime's caml_make_vect), `caml_array_blit`
# (Stdlib's Array.unsafe_blit, memmove semantics) and `caml_string_compare` (String.compare).
SORT = False
SORT_PRIMS = {'caml_array_make': ('makeVect', 2, False), 'caml_array_blit': ('arrBlit', 5, False),
              'caml_string_compare': ('compare', 2, True)}
SORT_ETA = {'%array_length', '%array_safe_get', '%array_unsafe_get', '%array_safe_set', '%array_unsafe_set',
            '%string_length', '%string_safe_get', '%string_unsafe_get', 'caml_string_compare'}
# --intconv (with --sort; Base's int_conversions.ml and
# int_string_conversions.ml and the Int/Int32/Int64/Int63/Nativeint string conversions):
# boxed integers `int32`, `int64`, `nativeint` (amd64: 64 bits) as `.int` values of their
# width (Ty.int32/int64/nativeint), their literals (`0x80000000l`, `0L`: the compiler's own
# value, dump.ml), their primitives below by name, ordering and `compare` on them, shift
# amounts that are not literals (the interpreter is stuck outside [0, bits)); the runtime's
# integer formatting and parsing (caml_format_int, caml_int32_format, ..., caml_int_of_string,
# ...: .format/.parseInt), caml_lex_engine (.lexEngine), caml_blit_bytes (.blitBytes), Base's
# clz stubs (.clz); `Printf.sprintf` of a literal format that is exactly one integer
# conversion `%d`/`%x` (with the size letter of the argument's type) as `.format`, and
# `Scanf.sscanf s "%x" Fn.id` (`%lx`, `%Lx`, `%nx`) as `.scanHex` (library models: TRUST).
# Off: all of these stay rejected.
INTCONV = False
INT_WIDTH = {'int32': 32, 'int64': 64, 'nativeint': 64}
INTCONV_PRIMS = {
    '%int32_of_int': ('(.sext 32)', 1, True), '%int32_to_int': ('.ident', 1, True),
    '%int64_of_int': ('.ident', 1, True), '%int64_to_int': ('(.sext 63)', 1, True),
    '%int64_of_int32': ('.ident', 1, True), '%int64_to_int32': ('(.sext 32)', 1, True),
    '%nativeint_of_int': ('.ident', 1, True), '%nativeint_to_int': ('(.sext 63)', 1, True),
    '%nativeint_of_int32': ('.ident', 1, True), '%nativeint_to_int32': ('(.sext 32)', 1, True),
    '%int64_of_nativeint': ('.ident', 1, True), '%int64_to_nativeint': ('.ident', 1, True),
    'caml_format_int': ('(.format 63)', 2, True), 'caml_int32_format': ('(.format 32)', 2, True),
    'caml_int64_format': ('(.format 64)', 2, True), 'caml_nativeint_format': ('(.format 64)', 2, True),
    'caml_int_of_string': ('(.parseInt 63)', 1, False), 'caml_int32_of_string': ('(.parseInt 32)', 1, False),
    'caml_int64_of_string': ('(.parseInt 64)', 1, False), 'caml_nativeint_of_string': ('(.parseInt 64)', 1, False),
    'caml_lex_engine': ('.lexEngine', 3, False), 'caml_blit_bytes': ('.blitBytes', 5, False),
    'Base_int_math_int_clz': ('(.clz 63)', 1, True), 'Base_int_math_int32_clz': ('(.clz 32)', 1, False),
    'Base_int_math_int64_clz': ('(.clz 64)', 1, False), 'Base_int_math_nativeint_clz': ('(.clz 64)', 1, False),
}
for _w, _n in INT_WIDTH.items():
    for _op, _l, _t in (('neg', 'negN', True), ('add', 'addN', True), ('sub', 'subN', True), ('mul', 'mulN', True),
                        ('and', 'landN', True), ('or', 'lorN', True), ('xor', 'lxorN', True),
                        ('lsl', 'lslN', False), ('lsr', 'lsrN', False), ('asr', 'asrN', False)):
        INTCONV_PRIMS[f'%{_w}_{_op}'] = (f'(.{_l} {_n})', 1 if _op == 'neg' else 2, _t)
INTCONV_CENSUS = {'asttypes.constant.Const_int32', 'asttypes.constant.Const_int64',
                  'asttypes.constant.Const_nativeint'}
# The integer formats of `Printf.sprintf` / `Scanf.sscanf` the slice models, by argument type.
INT_FORMATS = {('int', 'd'): ('%d', 'Int', 'Int_d'), ('int', 'x'): ('%x', 'Int', 'Int_x'),
               ('int32', 'd'): ('%ld', 'Int32', 'Int_d'), ('int32', 'x'): ('%lx', 'Int32', 'Int_x'),
               ('int64', 'd'): ('%Ld', 'Int64', 'Int_d'), ('int64', 'x'): ('%Lx', 'Int64', 'Int_x'),
               ('nativeint', 'd'): ('%nd', 'Nativeint', 'Int_d'), ('nativeint', 'x'): ('%nx', 'Nativeint', 'Int_x')}
INT_TYPES = (['int'], ['int32'], ['int64'], ['nativeint'])
# Primitives that read or write the heap: not total (they may be stuck or raise), and never
# evaluated at each use of a top-level value.
STRINGS_CENSUS = {'typedtree.expression_desc.Texp_while', 'parsetree.expression_desc.Pexp_while',
                  'typedtree.expression_desc.Texp_for', 'parsetree.expression_desc.Pexp_for',
                  'parsetree.constant_desc.Pconst_char', 'parsetree.pattern_desc.Ppat_interval'}


def mrecord_ty(t):
    return bool(t) and t[0] == 'mrecord'

def enum_ty(t):
    # --heap: an open row of constant tags too (dump.ml `openpoly`), typed `.any`.
    return t and (t[0] == 'enum' or (HEAP and t[0] == 'openpoly'))

def tyname(t, fnok=False):
    if t and t[0] == 'arrow' and len(t) > 3 and t[3] and not fnok:
        reject('type outside slice: ' + str(t))
    if HEAP and t and t[0] == 'openpoly': return '.any'
    if enum_ty(t): return '(.enum [' + ', '.join(q(c) for c in t[2:]) + '])'
    if STRINGS and t == ['char']: return '.char'
    if INTCONV and t and len(t) == 1 and t[0] in INT_WIDTH: return '.' + t[0]
    if STRINGS and t == ['bytes']: return '.any'
    if STRINGS and t == ['polyvariant']: return '.any'
    # --strings: every array is a heap block or a literal table (`.any`).
    if STRINGS and t and t[0] == 'array': tyname(t[1], fnok); return '.any'
    if t in (['array', ['int']], ['iarray', ['int']]): return '.intArray'
    if t == ['string']: return '.str'
    if t and t[0] == 'variable': return '.any'
    if ADT and t and t[0] == 'adt': return '.any'
    # --heap: a heap block's location, and an exception value.
    if HEAP and mrecord_ty(t): return '.any'
    if HEAP and t == ['exn']: return '.any'
    # --adt: a list of anything but int (Ty.list admits int elements only): `.any`.
    if ADT and t and t[0] == 'list' and t != ['list', ['int']]:
        tyname(t[1], fnok); return '.any'
    # Optional-argument values (`?x`): an option of any slice type (int option stays `.option`).
    if t and t[0] == 'option' and t != ['option', ['int']]: return '(.opt ' + tyname(t[1], fnok or STRINGS) + ')'
    # Immutable regular records: a tuple of the fields in declaration (= block) order.
    if t and t[0] == 'record': return '(.tuple [' + ', '.join(tyname(f[1], fnok) for f in t[2:]) + '])'
    if t and t[0] == 'tuple': return '(.tuple [' + ', '.join(tyname(x, fnok) for x in t[1:]) + '])'
    if fnok and t and t[0] == 'arrow': return '.fn'
    return base.typename(t, fnok)

def adt_inside(t):
    return isinstance(t, list) and bool(t) and (t[0] in ('adt', 'record', 'mrecord', 'polyvariant') or any(adt_inside(x) for x in t[1:]))

def strip_labels(t):
    """The base slice's view of an arrow type: labels dropped (they are matched first)."""
    if t and t[0] == 'arrow': return ['arrow', strip_labels(t[1]), strip_labels(t[2])]
    return t

def arrow_labels(t):
    out = []
    while t and t[0] == 'arrow':
        out.append(t[3] if len(t) > 3 else ''); t = t[2]
    return out

def tmc_rewrite(e, fid, n=[0]):
    """--strings: [@tail_mod_cons] (dump.ml `tmc`). The TMC transformation evaluates the other
    arguments of a constructor whose argument is a self-call in TMC position before that call
    (the call fills the constructor's hole afterwards); without it the pinned compiler evaluates
    constructor arguments right to left (the call first). Rewritten as `let tmp = arg in C (tmp,
    call)` along TMC positions (function body, match/if arms, let body, the second operand of
    `;`, constructor arguments); at most one non-trivial other argument (else rejected).
    Evidence: extended/strings.ml tmc_order."""
    def is_call(a):
        if a['k'] == 'Texp_apply' and a['head']['k'] == 'Texp_ident' and a['head'].get('id') == fid: return True
        return a['k'] == 'Texp_construct' and any(is_call(b) for b in a['args'])
    k = e['k']
    if k == 'Texp_construct':
        idx = [i for i, a in enumerate(e['args']) if is_call(a)]
        if not idx: return e
        if len(idx) > 1: reject('tail_mod_cons: several calls in one constructor')
        i = idx[0]
        args = list(e['args'])
        args[i] = tmc_rewrite(args[i], fid)
        others = [j for j, a in enumerate(args) if j != i and a['k'] not in ('Texp_ident', 'Texp_constant')]
        if len(others) > 1: reject('tail_mod_cons: several effectful constructor arguments')
        if not others: return dict(e, args=args)
        j = others[0]; a = args[j]
        n[0] += 1; tmp = f'tmc{n[0]}_{n[0]}'
        args[j] = {'k': 'Texp_ident', 'prim': 'null', 'path': tmp, 'id': tmp, 'head': tmp, 'headname': tmp,
                   'global': False, 'type': a['type'], 'extra': []}
        pat = {'k': 'Tpat_var', 'id': tmp, 'type': a['type'], 'extra': []}
        return {'k': 'Texp_let', 'rec': False, 'bindings': [{'pat': pat, 'expr': a, 'tmc': False}],
                'body': dict(e, args=args), 'type': e['type'], 'extra': []}
    if k == 'Texp_match':
        return dict(e, cases=[dict(c, body=tmc_rewrite(c['body'], fid)) for c in e['cases']])
    if k == 'Texp_ifthenelse':
        return dict(e, yes=tmc_rewrite(e['yes'], fid), no=e['no'] and tmc_rewrite(e['no'], fid))
    if k == 'Texp_let': return dict(e, body=tmc_rewrite(e['body'], fid))
    if k == 'Texp_sequence': return dict(e, b=tmc_rewrite(e['b'], fid))
    return e

def local_chain(e):
    """--strings: `let g1 = fun .. in let [rec] g2 = fun .. in ... in body` with body a `fun` or
    an identifier naming one of the gi: (the lets, body), else None."""
    lets = []
    ids = set()
    while e['k'] == 'Texp_let' and len(e['bindings']) == 1 and e['bindings'][0]['pat']['k'] == 'Tpat_var' \
            and e['bindings'][0]['expr']['k'] == 'Texp_function' and not e['bindings'][0]['expr'].get('extra') \
            and not e['bindings'][0]['pat'].get('extra'):
        lets.append(e); ids.add(e['bindings'][0]['pat']['id']); e = e['body']
    if not lets: return None
    if e['k'] == 'Texp_function': return lets, e
    if e['k'] == 'Texp_ident' and e['id'] in ids and not e.get('extra'): return lets, e
    return None

class ExtTranslator(base.Translator):
    def __init__(self, tree, units=None, entries=None):
        super().__init__(tree, units, entries)
        # --adt: OCaml's primed names (`set'`, Base's map.ml) are ordinary identifiers; the
        # name is only ever a Lean string literal (q()), never a Lean identifier.
        if ADT: self.TOP_NAME = "[a-z_][A-Za-z0-9_']*"
        # --heap: a whole-API slice (Core's Doubly_linked: about 90 functions) is larger.
        if HEAP: self.FUNCTION_MAX = 512
        # --strings: char ranges ('\\000'..'\\255') are the typer's nested or-patterns, one
        # JSON level pair per alternative (flattened in the translation: .or of constants).
        if STRINGS: self.AST_DEPTH = 600

        self.lifted = {}        # ident key of a local function -> (Lean name, arity, captured slots)
        self.lifted_defs = []   # Func literals of lifted functions
        self.lifted_caps = {}   # ident key of a local function -> keys of its captured variables
        self.lifted_capids = {} # ident key of a local function -> ids of its captured variables
        self.globals = {}       # ident key of a top-level value -> Lean name
        self.prim_ids = {}      # ident key of a structure-level external -> primitive
        self.arrays = {}        # ident key -> Lean array literal (closure over a literal array)
        self.opens = []
        self.module_aliases = {}
        self.str_keys = set()   # aliases of Stdlib.Printf.sprintf / string_of_int
        self.closure_globals = set()  # `let x = e in fun ...` values lifted to 0-ary functions
        self.fields = 0         # fresh variables of record field accesses (--adt)
        self.eta_names_done = set()  # --sort: primitive wrappers emitted
        self.sprintf_keys = set()    # --intconv: aliases of Stdlib.Printf.sprintf
        # --intconv: int32/int64/nativeint literals (suffixes l, L, n): their value is the
        # compiler's (dump.ml), in range by OCaml's typing.
        if INTCONV: self.INT_SUFFIXES = ('l', 'L', 'n')

    # ---------- types
    def ty(self, t, fnok=False): return tyname(t, fnok)

    # ---------- patterns
    def pat(self, p, irrefutable=False, handler=False, fnok=False):
        check_node(p)
        k = p['k']; t = p.get('type')
        if k in ('Tpat_alias', 'Tpat_exception') and not HEAP: reject(k)
        if k == 'Tpat_exception': reject('exception pattern outside a match case')
        if k == 'Tpat_alias':
            # `p as x`: binds the whole value too (.alias); in a handler, of an exception value.
            inner = self.pat(p['pat'], irrefutable, handler, fnok)
            self.var_types[self.key(p['id'])] = t
            self.bound.add(self.key(p['id']))
            return f'(.alias {inner} {self.slot(p["id"])})'
        if HEAP and handler and k == 'Tpat_var':
            # `with e -> ...` / `exception e -> ...`: e is the exception value (Val.exn).
            self.var_types[self.key(p['id'])] = ['exn']
            self.bound.add(self.key(p['id'])); return f'(.var {self.slot(p["id"])})'
        if handler and k == 'Tpat_var':
            # `with _exn -> e`: binds the exception; the body may not use it (checked: the
            # slot is not marked bound, so any use is an unbound identifier rejection).
            if not p['id'].startswith('_'): reject('exception handler pattern')
            return '.any'
        if not handler and enum_ty(t):
            if k == 'Tpat_any': return '.any'
            if k == 'Tpat_var':
                self.var_types[self.key(p['id'])] = t
                self.bound.add(self.key(p['id'])); return f'(.var {self.slot(p["id"])})'
            if k == 'Tpat_construct' and not p['args']:
                if irrefutable: reject('refutable pattern')
                return f'(.ctor {q(p["name"])})'
            if k == 'Tpat_variant' and p.get('tag') not in (None, 'null'):
                if irrefutable: reject('refutable pattern')
                return f'(.ctor {q(p["tag"])})'
            if k == 'Tpat_or':
                if irrefutable: reject('refutable pattern')
                return '(.or ' + lst([self.orpat(a) for a in self.flat_or(p)]) + ')'
            reject(k)
        if ADT and not handler and k == 'Tpat_construct' and t and t[0] == 'adt':
            return self.adt_pat(p, irrefutable, fnok)
        if STRINGS and not handler and k == 'Tpat_variant' and t == ['polyvariant'] and p.get('tag') not in (None, 'null'):
            if irrefutable: reject('refutable pattern')
            if p.get('arg') in (None, 'null'): return f'(.ctor {q(p["tag"])})'
            return f'(.tuple [(.ctor {q(p["tag"])}), {self.pat(p["arg"], irrefutable, fnok=fnok)}])'
        if STRINGS and handler and k == 'Tpat_or':
            # --strings: `with A _ | B -> ...` (binder-free exception alternatives; excPat .or).
            alts = [super(ExtTranslator, self).pat(a, handler=True) for a in self.flat_or(p)]
            if any('(.var ' in a for a in alts): reject('or-pattern alternative')
            return '(.or ' + lst(alts) + ')'
        if not handler and k == 'Tpat_record' and mrecord_ty(t):
            # A heap block's fields are read by expressions (.field), never by a pattern.
            reject('mutable record pattern')
        if not handler and k == 'Tpat_record':
            # Fields by block position; an omitted field (`; _`) is a wildcard.
            n = int(p['fields'][0]['n']) if p['fields'] else reject('record pattern')
            ps = ['.any'] * n
            for f in p['fields']:
                ps[int(f['pos'])] = self.pat(f['pat'], irrefutable, fnok=fnok)
            return '(.tuple ' + lst(ps) + ')'
        if not handler and k == 'Tpat_or':
            if irrefutable: reject('refutable pattern')
            return '(.or ' + lst([self.orpat(a) for a in self.flat_or(p)]) + ')'
        if not handler and t in (['array', ['int']], ['iarray', ['int']]):
            if k == 'Tpat_var':
                self.var_types[self.key(p['id'])] = t
                self.bound.add(self.key(p['id'])); return f'(.var {self.slot(p["id"])})'
            reject(k)
        if not handler and t == ['string'] and k == 'Tpat_var':
            self.var_types[self.key(p['id'])] = t
            self.bound.add(self.key(p['id'])); return f'(.var {self.slot(p["id"])})'
        if STRINGS and not handler and k == 'Tpat_constant' and p['c']['k'] == 'Const_char':
            if irrefutable: reject('refutable pattern')
            return f'(.int ({int(p["c"]["v"])}))'
        if not handler:
            tyname(t, fnok)
            if k == 'Tpat_tuple':
                return '(.tuple ' + lst([self.pat(x, irrefutable, fnok=fnok) for x in p['args']]) + ')'
            if k == 'Tpat_var':
                self.var_types[self.key(p['id'])] = t
                self.bound.add(self.key(p['id'])); return f'(.var {self.slot(p["id"])})'
        return super().pat(p, irrefutable, handler, fnok)
    def adt_pat(self, p, irrefutable, fnok):
        if p['existential']: reject('existential constructor pattern')
        if irrefutable: reject('refutable pattern')
        name = p['name']
        if p['constant'] or p['constant'] == 'true':
            return f'(.ctor {q(name)})'
        n = int(p['inline'])
        if n == -2: reject('inline record with mutable fields')
        if n >= 0:
            # One argument pattern over the inline record: a record pattern (fields by
            # block position, omitted ones wildcards) or `_`; binding it as a whole rejects.
            if len(p['args']) != 1: reject('inline record pattern')
            a = p['args'][0]; check_node(a)
            if a['k'] == 'Tpat_any': ps = ['.any'] * n
            elif a['k'] == 'Tpat_record':
                ps = ['.any'] * n
                for f in a['fields']:
                    if int(f['n']) != n: reject('inline record pattern')
                    ps[int(f['pos'])] = self.pat(f['pat'], irrefutable, fnok=fnok)
            else: reject('inline record bound as a whole')
        else:
            if len(p['args']) != int(p['arity']): reject('constructor pattern arity')
            ps = [self.pat(a, irrefutable, fnok=fnok) for a in p['args']]
        return '(.tuple ' + lst([f'(.ctor {q(name)})'] + ps) + ')'

    def adt_expr(self, x, fnok):
        name = x['name']
        if x['constant'] or x['constant'] == 'true':
            return f'(.const (.ctor {q(name)}))', True
        n = int(x['inline'])
        if n == -2: reject('inline record with mutable fields')
        if n >= 0:
            if len(x['args']) != 1: reject('inline record expression')
            r = x['args'][0]; check_node(r)
            if r['k'] != 'Texp_record' or r['extended']: reject('inline record expression')
            fs = sorted(r['fields'], key=lambda f: int(f['pos']))
            if [int(f['pos']) for f in fs] != list(range(n)) or any(f['def'] is None for f in fs): reject('record fields')
            args = [self.expr(f['def'], fnok) for f in fs]
        else:
            if len(x['args']) != int(x['arity']): reject('constructor arity')
            args = [self.expr(a, fnok) for a in x['args']]
        ordered(args)
        # The constructor tag first: a constant, evaluated last (right to left), no effect.
        return '(.tuple ' + lst([f'(.const (.ctor {q(name)}))'] + [a for a, _ in args]) + ')', all(b for _, b in args)

    def flat_or(self, p):
        if p['k'] == 'Tpat_or': return [x for a in p['args'] for x in self.flat_or(a)]
        return [p]
    def orpat(self, p):
        check_node(p)
        if p['k'] == 'Tpat_construct' and not p['args'] and enum_ty(p['type']): return f'(.ctor {q(p["name"])})'
        if p['k'] == 'Tpat_variant' and p.get('tag') not in (None, 'null') and enum_ty(p['type']): return f'(.ctor {q(p["tag"])})'
        if p['k'] == 'Tpat_constant' and p['c']['k'] == 'Const_int': return f'(.int ({p["c"]["v"]}))'
        if STRINGS and p['k'] == 'Tpat_constant' and p['c']['k'] == 'Const_char': return f'(.int ({int(p["c"]["v"])}))'
        if ADT and p['k'] == 'Tpat_construct' and p['type'] and p['type'][0] == 'adt':
            r = self.adt_pat(p, False, False)
            if '(.var ' in r: reject('or-pattern alternative')
            return r
        if HEAP:
            # --heap: any binder-free alternative (Base's `[] | [_] as res`): orPat binds nothing.
            r = self.pat(p)
            if '(.var ' in r or '(.alias ' in r: reject('or-pattern alternative')
            return r
        reject('or-pattern alternative')

    # ---------- identifiers
    def prim_of(self, x):
        if x.get('prim') not in (None, 'null'): return x['prim']
        k = self.chase(self.ident_key(x))
        return self.prim_ids.get(k)

    def expr(self, x, fnok=False):
        check_node(x)
        k = x['k']; t = x['type']
        # --strings: function values wherever OCaml's typing gives a function type (a
        # function returning a function, a match choosing one, a let-bound one: Base's
        # `get_char_equal`); they are `.fn`/`.closure` values, applied by `callVal`.
        if STRINGS and t and t[0] == 'arrow': fnok = True
        if k == 'Texp_setfield' and not HEAP: reject(k)
        if HEAP:
            r = self.heap_expr(x, fnok)
            if r is not None: return r
        if k == 'Texp_ident':
            key = self.chase(self.ident_key(x)) if x['id'] is not None or x['global'] or True else None
            if key in self.globals:
                # a closure value lifted by function() is emitted there, not reached
                if key not in self.closure_globals: self.reached.add(key)
                return f'(.call {q(self.globals[key])} [])', True
            if key in self.arrays: return self.arrays[key], True
            if x['id'] is not None and self.key(x['id']) in self.bound:
                tyname(t, fnok)
                return f'(.var {self.slot(x["id"])})', True
            target = self.resolve(x)
            if target is not None:
                if not fnok: reject('function value')
                # --heap: a polymorphic result (`Option.map ~f:Elt.value`) passes through as .any.
                n = self.arity_any(strip_labels(t)) if HEAP else base.full_arrow(strip_labels(t))
                if n != target[1]: reject('function value arity')
                return f'(.const (.fn {q(target[0])}))', True
            if SORT and fnok and t and t[0] == 'arrow' and (x['id'] is None or self.key(x['id']) not in self.bound):
                r = self.eta_prim(x)
                if r is not None: return r, True
            if x['id'] is not None and self.key(x['id']) in self.lifted:
                if STRINGS and fnok:
                    # --strings: a local function as a function value (Base's `~not_found`):
                    # its closure over its captured variables (none: the plain function).
                    lname, arity, caps = self.lifted[self.key(x['id'])]
                    if any(c not in self.bound for c in self.lifted_caps[self.key(x['id'])]): reject('local function value out of its scope')
                    if not caps: return f'(.const (.fn {q(lname)}))', True
                    return f'(.closure {q(lname)} {lst([f"(.var {c})" for c in caps])} [])', True
                reject('function value')
            return super().expr(x, fnok)
        if k in ('Texp_while', 'Texp_for') and not STRINGS: reject(k)
        if STRINGS:
            r = self.strings_expr(x, fnok)
            if r is not None: return r
        if k == 'Texp_constant' and x['c']['k'] == 'Const_string':
            # A string value: only passed on (no string primitive is modelled), so its
            # contents never reach an outcome except through a printf raise (hidden).
            msg = x['c']['v']
            if any(not 32 <= ord(c) <= 126 for c in msg): reject('string literal characters')
            return f'(.const (.message {q(msg)}))', True
        if ADT and k == 'Texp_construct' and t and t[0] == 'adt':
            return self.adt_expr(x, fnok)
        if k == 'Texp_construct' and enum_ty(t) and not x['args']:
            return f'(.const (.ctor {q(x["name"])}))', True
        if STRINGS and k == 'Texp_variant' and t == ['polyvariant'] and x.get('tag') not in (None, 'null'):
            # --strings: a tag of a row with arguments: `A is .ctor "`A", `A e is
            # .tuple [.ctor "`A", e] (the --adt encoding; OCaml's typing fixes the row).
            if x.get('arg') in (None, 'null'): return f'(.const (.ctor {q(x["tag"])}))', True
            a, ap = self.expr(x['arg'])
            return f'(.tuple [(.const (.ctor {q(x["tag"])})), {a}])', ap
        if k == 'Texp_variant':
            # A constant tag of a closed row of constant tags (dump.ml poly_tags): an enum
            # value named by the tag with its backquote; anything else is rejected.
            if not enum_ty(t) or x.get('tag') in (None, 'null'): reject('polymorphic variant')
            return f'(.const (.ctor {q(x["tag"])}))', True
        if k == 'Texp_construct' and x['name'] in ('true', 'false', '()', '[]', 'None', 'Some', '::'):
            return super().expr(x, fnok)
        if k == 'Texp_record':
            if x['extended']: reject('record update')
            fs = sorted(x['fields'], key=lambda f: int(f['pos']))
            if [int(f['pos']) for f in fs] != list(range(len(fs))) or any(f['def'] is None for f in fs): reject('record fields')
            # Fields evaluated right to left in declaration order (the pinned compiler, as
            # for tuples: extended/records.ml pins it), as evalList does.
            args = [self.expr(f['def'], fnok) for f in fs]; ordered(args)
            return '(.tuple ' + lst([a for a, _ in args]) + ')', all(b for _, b in args)
        if k == 'Texp_field':
            if not ADT: reject('Texp_field')
            # `e.l` on an immutable regular record (a tuple of its fields): bind the field
            # by a tuple pattern (the other fields wildcards) and return it.
            if x['mutable'] or not x['regular']: reject('record field access')
            r, rp = self.expr(x['record'])
            self.fields += 1
            v = self.slot(f'#field{self.fields}_{self.cur_name}')
            ps = ['.any'] * int(x['n']); ps[int(x['pos'])] = f'(.var {v})'
            return f'(.letIn (.tuple {lst(ps)}) {r} (.var {v}))', rp
        if k == 'Texp_assert':
            c, cp = self.expr(x['cond'])
            return f'(.assert {c} {q(x["file"])} ({x["line"]}) ({x["col"]}))', False
        if k == 'Texp_array':
            if INTCONV and not x['args']:
                # --intconv: the empty array `[||]` (Lexing.from_string's lex_mem): an empty
                # heap block (OCaml's shared empty atom; physical equality on arrays is
                # rejected, so the sharing is not observable).
                return '(.alloc [])', True
            reject('array literal outside an %identity conversion of a top-level table')
        if k == 'Texp_struct_item':
            if INTCONV and x.get('letmodule') not in (None, 'null'):
                # --intconv: `let module L = M in e`, M a module path: L.f resolves to M.f
                # (as a structure-level `module L = M`).
                target = ('global:' + x['path']) if x['global'] in (True, 'true') else (self.key(x['head']) + x['path'][len(x['path'].split('.')[0]):])
                self.module_aliases[self.key(x['letmodule'])] = target
                return self.expr(x['body'], fnok)
            if x.get('open') in (None, 'null') or x.get('override'): reject('local open form')
            return self.expr(x['body'], fnok)
        if k == 'Texp_let':
            if len(x['bindings']) == 1:
                v = x['bindings'][0]
                if v['expr']['k'] == 'Texp_function':
                    return self.local_function(v, x['body'], rec=x['rec'], fnok=fnok)
                if x['rec']: reject('local let rec')
            elif SORT and x['rec'] and all(v['expr']['k'] == 'Texp_function' for v in x['bindings']):
                return self.local_group(x['bindings'], x['body'], fnok)
            return self.let_(x, fnok)
        if k == 'Texp_apply':
            return self.apply(x, fnok)
        if k == 'Texp_function':
            # --strings: a lambda wherever a function value is expected (Base's `let is_delim =
            # match on with `char c' -> fun c -> ... | ...`): its closure (lambda_).
            if STRINGS: return self.lambda_(x), True
            reject('function value')
        if k == 'Texp_match':
            if x['effects']: reject('effect handlers')
            if x.get('partial'): reject('partial match')
            a, ap = self.expr(x['scrutinee']); cs, cp = self.cases(x['cases'])
            return f'(.matchWith {a} {cs})', ap and cp
        if k == 'Texp_tuple':
            args = [self.expr(a, fnok) for a in x['args']]; ordered(args)
            return '(.tuple ' + lst([a for a, _ in args]) + ')', all(b for _, b in args)
        if k == 'Texp_ifthenelse':
            c, cp = self.expr(x['cond']); a, ap = self.expr(x['yes'])
            b, bp = self.expr(x['no']) if x['no'] else ('(.const .unit)', True)
            return f'(.ite {c} {a} {b})', cp and ap and bp
        if k == 'Texp_sequence':
            a, ap = self.expr(x['a']); b, bp = self.expr(x['b'])
            return f'(.seq {a} {b})', ap and bp
        if k == 'Texp_try':
            if x['effects']: reject('effect handlers')
            a, ap = self.expr(x['scrutinee']); cs, cp = self.cases(x['cases'], True)
            return f'(.tryWith {a} {cs})', ap and cp
        return super().expr(x, fnok)

    # ---------- --strings
    def strings_expr(self, x, fnok):
        """The --strings constructs, or None for the other translations."""
        k = x['k']
        if k == 'Texp_constant' and x['c']['k'] == 'Const_string':
            # Any bytes (dump.ml writes bytes outside [32, 126] as \u00XX: one char per byte).
            bs = [ord(c) for c in x['c']['v']]
            if any(b > 255 for b in bs): reject('string literal bytes')
            return f'(.const (.str {lst([str(b) for b in bs])}))', True
        if k == 'Texp_constant' and x['c']['k'] == 'Const_char':
            return f'(.const (.int ({int(x["c"]["v"])})))', True
        if INTCONV and k == 'Texp_constant' and x['c']['k'] in ('Const_int32', 'Const_int64', 'Const_nativeint'):
            # The compiler's value of the literal (dump.ml), in its type's range by OCaml's typing.
            return f'(.const (.int ({int(x["c"]["v"])})))', True
        if k == 'Texp_while':
            c, _ = self.expr(x['cond']); b, _ = self.expr(x['body'])
            return f'(.whileLoop {c} {b})', False
        if k == 'Texp_for':
            lo, _ = self.expr(x['lo']); hi, _ = self.expr(x['hi'])
            # The index is an immutable int variable of the body (also when written `_`).
            self.var_types[self.key(x['id'])] = ['int']
            self.bound.add(self.key(x['id']))
            b, _ = self.expr(x['body'])
            up = 'true' if x['up'] in (True, 'true') else 'false'
            return f'(.forLoop {self.slot(x["id"])} {lo} {hi} {up} {b})', False
        if k == 'Texp_apply':
            f = x['head']; check_node(f)
            if f['k'] != 'Texp_ident' or f.get('extra'): return None
            prim = self.prim_of(f)
            if SORT and prim in ('%incr', '%decr'):
                # `incr r` / `decr r` on a variable r: `r := !r + 1` (wrapping), r read once
                # (a variable: no effect to order).
                es = x['args']
                if len(es) != 1 or (x.get('labels') or [''])[0] or es[0]['k'] != 'Texp_ident' or es[0]['id'] is None \
                        or self.key(es[0]['id']) not in self.bound or not mrecord_ty(es[0]['type']): reject('incr/decr argument')
                r = f'(.var {self.slot(es[0]["id"])})'
                op = 'add' if prim == '%incr' else 'sub'
                return f'(.setField {r} 0 (.prim .{op} [(.field {r} 0), (.const (.int 1))]))', False
            if INTCONV and prim in INTCONV_PRIMS:
                es = x['args']; labels = x.get('labels') or [''] * len(es)
                if any(a.get('k') == 'Omitted' for a in es) or any(labels): reject('partial or labelled primitive application')
                op, arity, total = INTCONV_PRIMS[prim]
                if len(es) != arity: reject('application arity')
                for a in es: check_node(a)
                if prim.startswith('caml_') and prim.endswith('_format') or prim == 'caml_format_int':
                    # Only the formats the interpreter models, as a literal (so the primitive is
                    # total: neither stuck nor raising).
                    fm = es[0]
                    if fm['k'] != 'Texp_constant' or fm['c']['k'] != 'Const_string' or fm['c']['v'] not in ('%d', '%x'): reject('integer format')
                args = [self.expr(a) for a in es]
                return f'(.prim {op} {lst([a for a, _ in args])})', total and all(b for _, b in args)
            if not (prim in STRING_PRIMS or (SORT and prim in SORT_PRIMS)): return None
            es = x['args']; labels = x.get('labels') or [''] * len(es)
            if any(a.get('k') == 'Omitted' for a in es): reject('partial primitive application')
            op, arity, total = SORT_PRIMS[prim] if SORT and prim in SORT_PRIMS else STRING_PRIMS[prim]
            # Labelled externals (Base's `unsafe_blit_string ~src ~src_pos ~dst ~dst_pos ~len`,
            # `unsafe_to_string ~no_mutation_while_string_reachable`): arguments in the
            # external's parameter order.
            es = self.order_args(f['type'], labels, es) if any(labels) else es
            if len(es) != arity: reject('application arity')
            for a in es: check_node(a)
            if op == 'compare' and prim != 'caml_string_compare' and any(a['type'] not in ((['int'], ['char']) + (INT_TYPES if INTCONV else ())) for a in es): reject('ordering type')
            args = [self.expr(a) for a in es]
            return f'(.prim .{op} {lst([a for a, _ in args])})', total and all(b for _, b in args)
        return None

    def eta_prim(self, x):
        """--sort: a primitive as a function value: the wrapper the compiler eta-expands it
        to, `fun x1 .. xn -> prim x1 .. xn` (arguments in the external's order), emitted once
        as the function named `<prim>/<n>`; None when x names no primitive."""
        prim = self.prim_of(x)
        if prim is None: return None
        if prim not in SORT_ETA: reject('primitive as a function value: ' + prim)
        op, arity, _ = SORT_PRIMS[prim] if prim in SORT_PRIMS else STRING_PRIMS[prim] if prim in STRING_PRIMS else PRIMS[prim]
        if self.arity_any(strip_labels(x['type'])) != arity: reject('primitive function value arity')
        name = f'{prim}/{arity}'
        if name not in self.eta_names_done:
            self.eta_names_done.add(name)
            ps = lst([f'(.var {i})' for i in range(arity)])
            self.lifted_defs.append(f'{{ name := {q(name)}, params := {ps}, types := {lst([".any"] * arity)}, ret := .any, '
                                    f'body := (.prim .{op} {ps}) }}')
        return f'(.const (.fn {q(name)}))'

    # ---------- --heap
    def heap_expr(self, x, fnok):
        """The --heap constructs, or None for the other translations."""
        k = x['k']; t = x['type']
        if k == 'Texp_record' and mrecord_ty(t):
            if x['extended']: reject('mutable record update')
            fs = sorted(x['fields'], key=lambda f: int(f['pos']))
            if [int(f['pos']) for f in fs] != list(range(int(t[2]))) or any(f['def'] is None for f in fs): reject('record fields')
            args = [self.expr(f['def'], fnok) for f in fs]
            return '(.alloc ' + lst([a for a, _ in args]) + ')', False
        if k == 'Texp_field' and mrecord_ty(x['record']['type']):
            if not x['regular']: reject('record field access')
            r, rp = self.expr(x['record'])
            return f'(.field {r} {int(x["pos"])})', rp
        if k == 'Texp_setfield':
            if not mrecord_ty(x['record']['type']) or not x['regular'] or not x['mutable']: reject('record field assignment')
            r, _ = self.expr(x['record']); v, _ = self.expr(x['value'])
            return f'(.setField {r} {int(x["pos"])} {v})', False
        if k == 'Texp_let' and x['rec'] and len(x['bindings']) == 1 and x['bindings'][0]['expr']['k'] == 'Texp_record':
            # `let rec x = { f1 = a1; ... } in body`: each field a variable (x itself or one
            # in scope) or a constant, so evaluating the fields neither allocates nor raises.
            v = x['bindings'][0]; p = v['pat']; e = v['expr']; check_node(p); check_node(e)
            if p['k'] != 'Tpat_var' or not mrecord_ty(e['type']) or e['extended']: reject('recursive value')
            self.var_types[self.key(p['id'])] = e['type']
            self.bound.add(self.key(p['id']))
            fs = sorted(e['fields'], key=lambda f: int(f['pos']))
            if [int(f['pos']) for f in fs] != list(range(int(e['type'][2]))) or any(f['def'] is None for f in fs): reject('record fields')
            args = []
            for f in fs:
                d = f['def']; check_node(d)
                if d.get('extra'): reject('recursive value field')
                if d['k'] == 'Texp_ident' and d['id'] is not None and self.key(d['id']) in self.bound:
                    args.append(f'(.var {self.slot(d["id"])})')
                elif d['k'] == 'Texp_constant' and d['c']['k'] == 'Const_int': args.append(self.expr(d)[0])
                else: reject('recursive value field')
            b, bp = self.expr(x['body'], fnok)
            return f'(.allocRec {self.slot(p["id"])} {lst(args)} {b})', False
        if k == 'Texp_match' and any(c['pat']['k'] == 'Tpat_exception' for c in x['cases']):
            if x['effects']: reject('effect handlers')
            a, _ = self.expr(x['scrutinee'])
            vcs = [c for c in x['cases'] if c['pat']['k'] != 'Tpat_exception']
            ecs = [dict(c, pat=c['pat']['pat']) for c in x['cases'] if c['pat']['k'] == 'Tpat_exception']
            for c in x['cases']: check_node(c['pat'])
            if x.get('partial') and vcs: reject('partial match')
            cs, _ = self.cases(vcs); es, _ = self.cases(ecs, True)
            return f'(.matchExc {a} {cs} {es})', False
        if k == 'Texp_ident':
            key = self.chase(self.ident_key(x))
            if key in self.globals:
                self.reached.add(key)
                return f'(.global {q(self.globals[key])})', True
        if k == 'Texp_apply':
            f = x['head']; check_node(f)
            if f['k'] != 'Texp_ident' or f.get('extra'): return None
            es = x['args']; labels = x.get('labels') or [''] * len(es)
            if any(a.get('k') == 'Omitted' for a in es) or any(labels): return None
            prim = self.prim_of(f)
            for a in es: check_node(a)
            if prim == '%makemutable':
                if len(es) != 1: reject('application arity')
                a, _ = self.expr(es[0], True)
                return f'(.alloc [{a}])', False
            if prim == '%field0' and len(es) == 1 and mrecord_ty(es[0]['type']):
                a, ap = self.expr(es[0])
                return f'(.field {a} 0)', ap
            if prim == '%setfield0':
                if len(es) != 2 or not mrecord_ty(es[0]['type']): reject('application arity')
                r, _ = self.expr(es[0]); v, _ = self.expr(es[1], True)
                return f'(.setField {r} 0 {v})', False
            if prim in ('%eq', '%noteq'):
                if len(es) != 2: reject('application arity')
                for a in es:
                    at = a['type']
                    if not (mrecord_ty(at) or at in IMMEDIATE or enum_ty(at)): reject('physical equality type')
                args = [self.expr(a) for a in es]
                op = 'physEq' if prim == '%eq' else 'physNe'
                return f'(.prim .{op} {lst([a for a, _ in args])})', all(b for _, b in args)
            if prim in ('%raise', '%raise_notrace') and len(es) == 1 and es[0]['k'] == 'Texp_ident' \
                    and es[0]['id'] is not None and self.key(es[0]['id']) in self.bound and es[0]['type'] == ['exn']:
                return f'(.raiseVal (.var {self.slot(es[0]["id"])}))', False
        return None

    def let_(self, x, fnok):
        if len(x['bindings']) > 1:
            # `let p1 = e1 and p2 = e2 in b` (--adt): nested lets in source order (the
            # pinned compiler evaluates e1 first: extended/adts.ml `let_and`). No ei sees
            # another pattern's variables: they are bound only after every ei is translated
            # (identifiers are resolved by unique stamp, so an outer variable of the same
            # name keeps its own slot).
            if not ADT or x['rec']: reject('simultaneous let')
            es = [self.expr(v['expr']) for v in x['bindings']]
            ps = [self.pat(v['pat'], True) for v in x['bindings']]
            b, bp = self.expr(x['body'], fnok)
            for p, (a, _) in reversed(list(zip(ps, es))): b = f'(.letIn {p} {a} {b})'
            return b, bp and all(ap for _, ap in es)
        v = x['bindings'][0]; p = self.pat(v['pat'], True, fnok=STRINGS)
        a, ap = self.expr(v['expr']); b, bp = self.expr(x['body'], fnok)
        return f'(.letIn {p} {a} {b})', ap and bp

    # ---------- applications
    def order_args(self, head_type, labels, args):
        """Labelled arguments in the callee's parameter order (its type's labels)."""
        want = arrow_labels(head_type)
        # --strings: an application whose result is a function (`get_char_equal
        # ~case_sensitive : char -> char -> bool`): the arguments are the first parameters
        # (the typer lists exactly those; the callee's arity is checked by the caller).
        if STRINGS and len(want) > len(args) and sorted(want[:len(args)]) == sorted(labels): want = want[:len(args)]
        if len(want) != len(args): reject('application arity')
        # Optional arguments: the Typedtree has elaborated each into `Some e`, a ghost
        # `None`, or an option value passed on (`?x`); all are present (full application).
        if sorted(want) != sorted(labels): reject('labelled application')
        byl = {}
        for l, a in zip(labels, args):
            if l and l in byl: reject('labelled application')
            byl.setdefault(l, []).append(a)
        out = []
        for l in want: out.append(byl[l].pop(0))
        return out

    def apply(self, x, fnok):
        f = x['head']; check_node(f)
        if f.get('extra'): reject('application head extras')
        if STRINGS and f['k'] != 'Texp_ident':
            # --strings: a computed function value applied (`(pick k) c`): the arguments, then
            # the head (callVal; the pinned compiler's order: extended/strings2.ml head_order).
            es = x['args']; labels = x.get('labels') or [''] * len(es)
            if any(labels) or any(a.get('k') == 'Omitted' for a in es): reject('application head')
            if f['type'][0] != 'arrow' or self.arity_any(strip_labels(f['type'])) != len(es): reject('application arity')
            for a in es: check_node(a)
            h, _ = self.expr(f, True)
            args = [self.fnarg(a) for a in es]
            return f'(.callVal {h} {lst([a for a, _ in args])})', False
        if f['k'] != 'Texp_ident': reject('application head')
        es = x['args']; labels = x.get('labels') or [''] * len(es)
        if any(a.get('k') == 'Omitted' for a in es):
            return self.partial_app(x, f, es, labels, fnok)
        for a in es: check_node(a)
        # printf raise: invalid_argf/failwithf <format> args... ()
        name = f['path'].rsplit('.', 1)[-1]
        if name in PRINTF and self.is_printf(f):
            if not es or es[0]['k'] != 'Texp_constant' and not self.is_format(es[0]): reject('printf format')
            if es[-1]['k'] != 'Texp_construct' or es[-1]['name'] != '()': reject('printf arity')
            args = [self.printf_arg(a) for a in es[1:-1]]
            ordered(args)
            seq = '(.const (.message "<printf>"))'
            # Arguments are evaluated (they may raise), then the exception is raised.
            body = f'(.raise {q(PRINTF[name])} [(.const .hidden)])'
            for a, _ in reversed(args): body = f'(.seq (.prim .ident [(.tuple [{a}, (.const .unit)])]) {body})' if False else body
            if STRINGS and not all(p for _, p in args):
                # --strings: arguments that may raise or not terminate (Base's `length
                # tail_of_a`, a user call) are evaluated for their effects, right to left
                # (the pinned compiler's order: extended/strings.ml printf_order), before
                # the hidden raise; their values only feed the hidden message.
                body = f'(.raise {q(PRINTF[name])} [(.const .hidden)])'
                for a, _ in args: body = f'(.seq (.prim .ignore [{a}]) {body})'
                return body, False
            if not all(p for _, p in args): reject('printf argument evaluation order')
            return body, False
        if INTCONV:
            r = self.intconv_format(x, f, es, labels)
            if r is not None: return r
        prim = self.prim_of(f)
        if prim is not None:
            if prim not in PRIMS: reject('primitive ' + prim)
            op, arity, total = PRIMS[prim]
            if any(l for l in labels): reject('labelled primitive application')
            if len(es) != arity: reject('application arity')
            if op == 'ident':
                return self.identity(f, es[0])
            if op == 'ignore':
                a, ap = self.expr(es[0])
                return f'(.prim .ignore [{a}])', ap
            if op == 'raise':
                x2 = dict(x); x2.pop('labels', None)
                # Any external of %raise/%raise_notrace: the base translator's `raise`
                # (it recognises the Stdlib path), same constructor checks.
                x2['head'] = dict(f, path='Stdlib.raise', id=None, global_=True, headname='Stdlib', prim='%raise')
                x2['head']['global'] = True
                return super().expr(x2, fnok)
            if op in ('fst', 'snd') and (es[0]['type'][0] != 'tuple' or len(es[0]['type']) != 3): reject('projection type')
            if op in ('and', 'or'):
                a, ap = self.expr(es[0]); b, bp = self.expr(es[1])
                return f'(.{op} {a} {b})', ap and bp
            args = [self.expr(a) for a in es]; ordered(args)
            if op in ('lt', 'le', 'gt', 'ge') and any(a['type'] != ['int'] for a in es) \
                    and not (INTCONV and es[0]['type'] in INT_TYPES and all(a['type'] == es[0]['type'] for a in es)): reject('ordering type')
            if op in ('eq', 'ne') and not all(ground(a['type']) or enum_ty(a['type']) for a in es): reject('equality type')
            if op in ('eq', 'ne') and any(adt_inside(a['type']) for a in es): reject('equality type')
            if op in ('lsl', 'lsr'):
                amt = es[1]
                if (amt['k'] != 'Texp_constant' or amt['c']['k'] != 'Const_int' or not 0 <= int(amt['c']['v']) <= 62) \
                        and not (INTCONV and amt['k'] != 'Texp_constant'):
                    # --intconv: a computed amount (the interpreter is stuck outside [0, 62]).
                    reject('shift amount')
            if op in ('land', 'lor', 'lsl', 'lsr') and any(a['type'] != ['int'] for a in es): reject('bitwise type')
            if op in base.LITERAL_DIV and es[1]['k'] == 'Texp_constant' and es[1]['c']['k'] == 'Const_int' and int(es[1]['c']['v']) != 0:
                total = True
            return f'(.prim .{op} {lst([a for a, _ in args])})', total and all(b for _, b in args)
        key = self.chase(self.ident_key(f))
        if f['id'] is not None and self.key(f['id']) in self.lifted:
            lname, arity, caps = self.lifted[self.key(f['id'])]
            # Its captured variables must be in scope here (not inside a lambda lifted
            # without them).
            if any(c not in self.bound for c in self.lifted_caps[self.key(f['id'])]): reject('local function call out of its scope')
            ordered_es = self.order_args(f['type'], labels, es) if any(labels) else es
            if len(ordered_es) != arity: reject('application arity')
            args = [self.expr(a, True) for a in ordered_es]; ordered(args)
            capv = [f'(.var {c})' for c in caps]
            return f'(.call {q(lname)} {lst(capv + [a for a, _ in args])})', False
        target = self.resolve(f)
        if target is not None and target[0] in HIDDEN_ARGS:
            if len(es) != 1 or target[1] != 1 or any(labels): reject('hidden argument application')
            # F's own parameter type must admit `.hidden` (a type variable, `.any`): callFunc
            # checks it (admitsList), so any other parameter type is a stuck run, never a result.
            self.formatting_value(es[0], HIDDEN_ARGS[target[0]])
            return f'(.call {q(target[0])} [(.const .hidden)])', False
        if CLOSURES and fnok and target is not None and len(es) < target[1] and x['type'] and x['type'][0] == 'arrow':
            return self.prefix_app(f, es, labels, target)
        if INTCONV and HEAP and target is not None and target[1] == 0 and es and key in self.globals \
                and f['type'] and f['type'][0] == 'arrow' and not any(labels):
            # --intconv: a top-level function value (a global, see register) applied.
            if self.arity_any(strip_labels(f['type'])) != len(es): reject('application arity')
            self.reached.add(key)
            args = [self.fnarg(a) for a in es]
            return f'(.callVal (.global {q(self.globals[key])}) {lst([a for a, _ in args])})', False
        if target is not None or (f['id'] is not None and self.key(f['id']) in self.bound):
            ordered_es = self.order_args(f['type'], labels, es) if any(labels) else es
            args = [self.fnarg(a) for a in ordered_es]; ordered(args)
            if target is not None:
                if len(args) != target[1]: reject('application arity')
                return f'(.call {q(target[0])} {lst([a for a, _ in args])})', all(b for _, b in args) and self.is_total(target[0])
            if f['type'][0] != 'arrow' or self.arity_any(strip_labels(f['type'])) != len(args): reject('application arity')
            return f'(.callVal (.var {self.slot(f["id"])}) {lst([a for a, _ in args])})', False
        if x['type'] == ['string'] and f['path'].rsplit('.', 1)[-1] in ('sprintf', 'string_of_int') \
                and f['path'] in ('Stdlib.Printf.sprintf', 'Stdlib.string_of_int', 'sprintf', 'Int.to_string', 'to_string') \
                or (x['type'] == ['string'] and self.chase(self.ident_key(f)) in self.str_keys):
            return self.printf_arg(x)
        if any(labels): reject('labelled application' + (' of ' + f['path'] if STRINGS else ''))
        x2 = dict(x); x2.pop('labels', None)
        if f['id'] is None and f['global'] and f['headname'] == 'Stdlib' and f['path'] in ('Stdlib.invalid_arg', 'Stdlib.failwith'):
            # Extended slice: Invalid_argument/Failure messages are not modelled (hidden),
            # whether literal or computed, so both translate alike; the argument is
            # evaluated first (it may raise).
            if len(es) != 1: reject('application arity')
            a, ap = self.expr(es[0])
            cls = 'Invalid_argument' if f['path'] == 'Stdlib.invalid_arg' else 'Failure'
            return f'(.seq (.prim .ignore [{a}]) (.raise {q(cls)} [(.const .hidden)]))', False
        return super().expr(x2, fnok)

    def int_format(self, e, ty, conv):
        """e is the format literal of exactly one integer conversion `%d`/`%x` of type ty
        (no flag, padding or precision), checked on the compiler's format AST and string."""
        check_node(e)
        key = (ty[0] if ty in INT_TYPES else None, conv)
        if key not in INT_FORMATS or not self.is_format(e) or len(e['args']) != 2: return False
        want, ctor, iconv = INT_FORMATS[key]
        fmt, st = e['args']
        if st['k'] != 'Texp_constant' or st['c']['k'] != 'Const_string' or st['c']['v'] != want: return False
        if fmt['k'] != 'Texp_construct' or fmt['name'] != ctor or len(fmt['args']) != 4: return False
        a = fmt['args']
        return a[0].get('name') == iconv and a[1].get('name') == 'No_padding' and a[2].get('name') == 'No_precision' \
            and a[3].get('name') == 'End_of_format' and all(not b['args'] for b in a)

    def intconv_format(self, x, f, es, labels):
        """--intconv: `Printf.sprintf <one %d/%x conversion> e` (.format) and
        `Scanf.sscanf s <one %x conversion> Fn.id` (.scanHex), else None."""
        name = f['path'].rsplit('.', 1)[-1]
        stdlib = f['id'] is None and f['global'] and f['headname'] == 'Stdlib'
        key = self.chase(self.ident_key(f))
        is_sprintf = name == 'sprintf' and ((stdlib and f['path'] == 'Stdlib.Printf.sprintf') or key in self.sprintf_keys)
        if is_sprintf and len(es) == 2 and not any(labels):
            ty = es[1]['type']
            for conv in ('d', 'x'):
                if self.int_format(es[0], ty, conv):
                    n = 63 if ty == ['int'] else INT_WIDTH[ty[0]]
                    a, ap = self.expr(es[1])
                    fs = INT_FORMATS[(ty[0], conv)][0]
                    return f'(.prim (.format {n}) [(.const (.str {lst([str(ord(c)) for c in fs])})), {a}])', ap
            reject('sprintf format')
        if name == 'sscanf' and stdlib and f['path'] == 'Stdlib.Scanf.sscanf':
            if len(es) != 3 or any(labels): reject('sscanf arity')
            ty = x['type']
            if not self.int_format(es[1], ty, 'x'): reject('sscanf format')
            k = es[2]; check_node(k)
            if k['k'] != 'Texp_ident' or self.prim_of(k) != '%identity' or k.get('extra'): reject('sscanf continuation')
            n = 63 if ty == ['int'] else INT_WIDTH[ty[0]]
            a, _ = self.expr(es[0])
            return f'(.prim (.scanHex {n}) [{a}])', False
        return None

    def formatting_value(self, e, formatters):
        """--hidden-arg: e is built from constants, variables, tuples, list constructors and
        full applications of the designated formatters only (else rejected)."""
        check_node(e)
        k = e['k']
        if e.get('extra'): reject('hidden argument')
        if k == 'Texp_constant' and e['c']['k'] in ('Const_int', 'Const_string'): return
        if k == 'Texp_ident' and e['id'] is not None and self.key(e['id']) in self.bound: return
        if STRINGS and k == 'Texp_field' and not e['mutable'] and e['regular']:
            # --strings: a field of an immutable record (Base's `t.pattern`): reading it
            # neither raises nor changes state.
            self.formatting_value(e['record'], formatters); return
        if k == 'Texp_tuple':
            for a in e['args']: self.formatting_value(a, formatters)
            return
        if k == 'Texp_construct' and (e['name'] in ('::', '[]') or (ADT and e['type'] and e['type'][0] == 'adt')):
            for a in e['args']: self.formatting_value(a, formatters)
            return
        if k == 'Texp_apply':
            h = e['head']; check_node(h)
            if h['k'] != 'Texp_ident' or any(a.get('k') == 'Omitted' for a in e['args']) or any(e.get('labels') or []): reject('hidden argument')
            # --adt: `x |> f` is `f x`; `f x` where f is a function-valued variable whose
            # source name is a designated formatter (Base's `key |> sexp_of_key`, the
            # caller's converter: its totality and purity are the same reviewed contract).
            args = e['args']
            if ADT and self.prim_of(h) == '%revapply' and len(args) == 2:
                g = args[1]; check_node(g)
                if g['k'] == 'Texp_ident' and g['id'] is not None and self.key(g['id']) in self.bound:
                    if g['id'].rsplit('_', 1)[0] not in formatters: reject('hidden argument formatter')
                    self.formatting_value(args[0], formatters); return
                h, args = g, [args[0]]
                e = dict(e, head=g, args=args)
            if ADT and h['id'] is not None and self.key(h['id']) in self.bound:
                if h['id'].rsplit('_', 1)[0] not in formatters: reject('hidden argument formatter')
                for a in args: self.formatting_value(a, formatters)
                return
            # Looked up without resolve(): a formatter is not translated, so not reached.
            hk = None if h['id'] is None and h['global'] and h['headname'] == 'Stdlib' else self.chase(self.ident_key(h))
            t = self.functions.get(hk)
            if t is None or t[0] not in formatters or len(e['args']) != t[1]: reject('hidden argument formatter')
            for a in e['args']: self.formatting_value(a, formatters)
            return
        reject('hidden argument')

    def partial_app(self, x, f, es, labels, fnok):
        """--closures: `f a ~l:b` omitting one contiguous block of f's parameters (the
        compiler's Omitted arguments): the closure of f over the given arguments before
        and after the block (Val.closure pre post). The given arguments must be
        variables or literals (evaluated when the closure is built, in any order)."""
        if not CLOSURES: reject('Omitted')
        if not fnok: reject('function value')
        target = self.resolve(f)
        if target is None: reject('partial application head')
        if not any(labels): reject('partial application without labels')
        # The typedtree lists the head's parameters in its type's order up to the last
        # given argument (trailing omitted parameters are not written): pad with Omitted.
        want = arrow_labels(f['type'])
        if len(want) != target[1] or len(es) > len(want): reject('application arity')
        labels = list(labels) + want[len(es):]
        es = list(es) + [{'k': 'Omitted'}] * (len(want) - len(es))
        ordered_es = self.order_args(f['type'], labels, es)
        om = [i for i, a in enumerate(ordered_es) if a.get('k') == 'Omitted']
        if om != list(range(om[0], om[-1] + 1)): reject('partial application omitting non-contiguous parameters')
        def arg(a):
            check_node(a)
            if a['k'] == 'Texp_ident' and a['id'] is not None and self.key(a['id']) in self.bound:
                return self.expr(a, True)[0]
            if a['k'] == 'Texp_constant' and a['c']['k'] == 'Const_int': return self.expr(a)[0]
            reject('partial application argument')
        pre = [arg(a) for a in ordered_es[:om[0]]]
        post = [arg(a) for a in ordered_es[om[-1] + 1:]]
        return f'(.closure {q(target[0])} {lst(pre)} {lst(post)})', True

    def prefix_app(self, f, es, labels, target):
        """--closures: `f a ~l:b` giving exactly f's first parameters (the compiler
        writes no Omitted for a trailing block): the closure of f over them."""
        if target[0] in getattr(self, 'eta_names', ()): reject('partial application of an eta-expanded function')
        want = arrow_labels(f['type'])[:len(es)]
        if STRINGS and sorted(want) == sorted(labels):
            # --strings: optional parameters given (the typer elaborated `?pos` into an option
            # value) and computed arguments (Base's `replace_first ?pos (create ~case_sensitive
            # pattern) ~in_:t`): OCaml evaluates them when it builds the closure, right to
            # left, as `.closure` does (evalList).
            byl = {}
            for l, a in zip(labels, es): byl.setdefault(l, []).append(a)
            ordered_es = [byl[l].pop(0) for l in want]
            for a in ordered_es: check_node(a)
            pre = [self.fnarg(a)[0] for a in ordered_es]
            return f'(.closure {q(target[0])} {lst(pre)} [])', False
        if sorted(want) != sorted(labels) or any(l.startswith('?') for l in want): reject('partial application labels')
        byl = {}
        for l, a in zip(labels, es): byl.setdefault(l, []).append(a)
        ordered_es = [byl[l].pop(0) for l in want]
        pre = []
        for a in ordered_es:
            check_node(a)
            if a['k'] == 'Texp_ident' and a['id'] is not None and self.key(a['id']) in self.bound: pre.append(self.expr(a, True)[0])
            elif a['k'] == 'Texp_constant' and a['c']['k'] == 'Const_int': pre.append(self.expr(a)[0])
            else: reject('partial application argument')
        return f'(.closure {q(target[0])} {lst(pre)} [])', True

    def arity_any(self, t):
        """Arity of a parameter's function type whose final result is ground or a type
        variable (a polymorphic result passes through as `.any`)."""
        n = 0
        while t and t[0] == 'arrow': n += 1; t = t[2]
        if not (ground(t) or (t and t[0] == 'variable')):
            # --adt: any result type the slice translates (tuples of type variables, ADTs,
            # lists): the result is only passed on, its type fixed by OCaml's typing.
            if not ADT or t[0] == 'arrow': reject('function value result type')
            tyname(t)
        return n

    def fnarg(self, a):
        if a['k'] == 'Texp_function': return self.lambda_(a), True
        if ADT and CLOSURES and a['k'] == 'Texp_match' and a['type'] and a['type'][0] == 'arrow' \
                and not a['effects'] and not a.get('partial') and not a.get('extra'):
            # A function-valued argument chosen by a match whose arms are lambdas (Base's
            # split_and_reinsert_boundary `~compare_key:(match into with `Left -> fun y ->
            # ... | `Right -> fun y -> ...)`): the match, each arm the lambda's closure.
            s, sp = self.expr(a['scrutinee'])
            out = []
            for c in a['cases']:
                if c['continuation'] or c['guard'] is not None: reject('function value')
                p = self.pat(c['pat'])
                check_node(c['body'])
                if c['body']['k'] != 'Texp_function': reject('function value')
                out.append(f'(.mk {p} (.const (.bool true)) {self.lambda_(c["body"])})')
            return f'(.matchWith {s} {lst(out)})', sp
        return self.expr(a, True)

    def is_printf(self, f):
        """The head names Base's invalid_argf/failwithf (or a local alias of them)."""
        return True if self.printf_ok(f) else False
    def printf_ok(self, f):
        k = self.chase(self.ident_key(f))
        return k in self.printf_keys
    def is_format(self, e):
        return e['k'] == 'Texp_construct' and e['name'] == 'Format'
    def printf_arg(self, a):
        t = a['type']
        if t == ['int'] or enum_ty(t): return self.expr(a)
        if t == ['string']:
            if a['k'] == 'Texp_constant': return '(.const .hidden)', True
            if a['k'] == 'Texp_ident' and a['id'] is not None and self.key(a['id']) in self.bound: return self.expr(a)
            if a['k'] == 'Texp_apply':
                h = a['head']
                hn = h['path'].rsplit('.', 1)[-1]
                if hn in ('sprintf', 'to_string', 'string_of_int') and (h['path'] in ('Stdlib.Printf.sprintf', 'Stdlib.string_of_int') or self.chase(self.ident_key(h)) in self.str_keys):
                    inner = [self.printf_arg(b) for b in a['args'][1 if hn == 'sprintf' else 0:]]
                    if not all(p for _, p in inner): reject('printf argument evaluation order')
                    return '(.prim .hiddenStr [])', True
        # --strings: any translatable argument (strings, chars, computed values): its value
        # only feeds the hidden message; it is evaluated for its effects (apply's printf raise).
        if STRINGS: return self.expr(a)
        reject('printf argument')

    def identity(self, f, a):
        """`%identity` externals: int array -> int (i)array on a literal table only,
        int -> int, bool -> int."""
        ft = f['type']
        if ft[0] != 'arrow': reject('identity type')
        src, dst = ft[1], ft[2]
        if src == ['bool'] and dst == ['int']:
            e, p = self.expr(a); return f'(.prim .boolToInt [{e}])', p
        if STRINGS and src == ['char'] and dst == ['int']:
            e, p = self.expr(a); return f'(.prim .ident [{e}])', p
        if STRINGS and src == ['int'] and dst == ['char']:
            e, p = self.expr(a); return f'(.prim .unsafeChr [{e}])', False
        if src == ['int'] and dst == ['int']:
            e, p = self.expr(a); return f'(.prim .ident [{e}])', p
        if src == ['array', ['int']] and dst in (['array', ['int']], ['iarray', ['int']]):
            if a['k'] != 'Texp_array': reject('array conversion of a non-literal')
            vals = []
            for v in a['args']:
                if v['k'] == 'Texp_constant' and v['c']['k'] == 'Const_int': vals.append(f'(.int ({v["c"]["v"]}))')
                else: reject('array literal element')
            return f'(.const (.arr {lst(vals)}))', True
        reject('identity type')

    # ---------- local functions and lambdas: lambda lifting
    def free_slots(self, node, own):
        """Bound-variable slots of the enclosing function that node reads (excluding own)."""
        out = []
        def walk(n):
            if isinstance(n, dict):
                if n.get('k') == 'Texp_ident' and n.get('id') not in (None, 'null'):
                    kk = self.key(n['id'])
                    if kk in self.bound and kk not in own and n['id'] not in out: out.append(n['id'])
                    # A call of (or a reference to) a lifted local function passes that
                    # function's captured variables, so they are read here too.
                    if kk in self.lifted and kk not in own:
                        for c in self.lifted_capids.get(kk, []):
                            if self.key(c) in self.bound and self.key(c) not in own and c not in out: out.append(c)
                for v in n.values(): walk(v)
            elif isinstance(n, list):
                for v in n: walk(v)
        walk(node); return out

    def local_function(self, v, body, rec, fnok, lname=None):
        p = v['pat']; e = v['expr']
        if p['k'] != 'Tpat_var': reject('local function pattern')
        fkey = self.key(p['id'])
        # Its own name (if recursive) is not a variable.
        caps = self.free_slots(e, {fkey})
        for c in caps:
            ct = self.var_types.get(self.key(c))
            if ct is not None and ct and ct[0] == 'arrow' and not CLOSURES: reject('captured function value')
        if lname is None:
            lname = f'{self.cur_name}.{p["id"].rsplit("_", 1)[0]}'
            if lname in self.names: reject('duplicate top-level name')
            self.names.add(lname)
        arity = len(e['params']) + ('cases' in e['body'])
        capslots = [self.slot(c) for c in caps]
        self.lifted[fkey] = (lname, arity, capslots)
        self.lifted_caps[fkey] = [self.key(c) for c in caps]
        self.lifted_capids[fkey] = list(caps)
        saved = (set(self.bound),)
        lit = self.function_lit(lname, e, caps)
        self.bound = saved[0]
        self.lifted_defs.append(lit)
        if body is None: return lit
        b, bp = self.expr(body, fnok)
        return b, bp

    def local_group(self, vs, body, fnok):
        """--sort: `let rec f1 = fun .. and f2 = fun .. in body`: every fi lambda-lifted to
        `outer.fi` with the same leading parameters, the variables of the enclosing function
        that any of them reads (so each fi calls each fj with them)."""
        keys = set()
        for v in vs:
            if v['pat']['k'] != 'Tpat_var': reject('local function pattern')
            keys.add(self.key(v['pat']['id']))
        caps = []
        for v in vs:
            for c in self.free_slots(v['expr'], keys):
                if c not in caps: caps.append(c)
        capslots = [self.slot(c) for c in caps]
        names = []
        for v in vs:
            p = v['pat']; e = v['expr']
            lname = f'{self.cur_name}.{p["id"].rsplit("_", 1)[0]}'
            if lname in self.names: reject('duplicate top-level name')
            self.names.add(lname); names.append(lname)
            fkey = self.key(p['id'])
            self.lifted[fkey] = (lname, len(e['params']) + ('cases' in e['body']), capslots)
            self.lifted_caps[fkey] = [self.key(c) for c in caps]
            self.lifted_capids[fkey] = list(caps)
        for v, lname in zip(vs, names):
            saved = set(self.bound)
            lit = self.function_lit(lname, v['expr'], caps)
            self.bound = saved
            self.lifted_defs.append(lit)
        return self.expr(body, fnok)

    def lambda_(self, a):
        """A closed lambda as an argument: lifted to a top-level function value. With
        --closures, a lambda capturing variables of the enclosing function: lifted with
        them as leading parameters, its value the closure over their values."""
        caps = self.free_slots(a, set())
        if caps and not CLOSURES: reject('lambda capturing variables')
        self.lam += 1
        lname = f'{self.cur_name}.lambda{self.lam}'
        if lname in self.names: reject('duplicate top-level name')
        self.names.add(lname)
        saved = set(self.bound)
        self.bound = set()
        lit = self.function_lit(lname, a, caps)
        self.bound = saved
        self.lifted_defs.append(lit)
        if not caps: return f'(.const (.fn {q(lname)}))'
        return f'(.closure {q(lname)} {lst([f"(.var {self.slot(c)})" for c in caps])} [])'

    def function_lit(self, name, e, caps):
        params = []; types = []
        for c in caps:
            self.bound.add(self.key(c))
            params.append(f'(.var {self.slot(c)})')
            types.append(tyname(self.var_types[self.key(c)], True))
        defaults = []
        for a in e['params']:
            if a['partial']: reject('partial parameter')
            if a['newtypes'] and not HEAP: reject('newtype parameter')
            self.note_types(a['pat'])
            if a.get('default') not in (None, 'null'):
                # `?x:(p = d)`: the parameter is the option value; the body starts with
                # `let p = match opt with Some v -> v | None -> d`. d must be a constant
                # (an int literal or a constant constructor): evaluating it has no effect,
                # so when OCaml evaluates it does not matter.
                if not a['label']: reject('optional parameter')
                d = a['default']
                if STRINGS and d['k'] == 'Texp_ident' and not d.get('extra') and self.resolve(d) is not None:
                    pass  # --strings: a top-level function as the default (Base's `?(drop = Char.is_whitespace)`)
                elif not (d['k'] == 'Texp_constant' and (d['c']['k'] == 'Const_int' or (INTCONV and d['c']['k'] == 'Const_char'))) and \
                        not (d['k'] == 'Texp_construct' and not d['args'] and enum_ty(d['type'])) and \
                        not (d['k'] == 'Texp_variant' and d.get('tag') not in (None, 'null') and enum_ty(d['type'])):
                    reject('optional parameter default')
                if d.get('extra'): reject('optional parameter default')
                opt = a['param'] + '#opt'; v = a['param'] + '#v'
                params.append(f'(.var {self.slot(opt)})')
                types.append('(.opt ' + tyname(a['pat']['type'], True) + ')' if a['pat']['type'] != ['int'] else '.option')
                defaults.append((opt, v, self.pat(a['pat'], True, fnok=STRINGS), d))
            else:
                if a['label'] and a['pat']['type'][:1] != ['option']: reject('optional parameter')
                params.append(self.pat(a['pat'], True, fnok=True)); types.append(tyname(a['pat']['type'], True))
        b = e['body']
        if 'expr' in b:
            body, _ = self.expr(b['expr'])
            for opt, v, pv, d in reversed(defaults):
                dv, _ = self.expr(d)
                body = (f'(.letIn {pv} (.matchWith (.var {self.slot(opt)}) [(.mk (.some (.var {self.slot(v)})) '
                        f'(.const (.bool true)) (.var {self.slot(v)})), (.mk .none (.const (.bool true)) {dv})]) {body})')
        elif defaults: reject('optional parameter default')
        else:
            if b['partial']: reject('partial function cases')
            if b['extra'] not in {None, 'Texp_constraint'}: reject(str(b['extra']))
            self.bound.add(self.key(b['param']))
            cs, _ = self.cases(b['cases'])
            params.append(f'(.var {self.slot(b["param"])})')
            t = e['type']
            for _ in e['params']: t = t[2]
            types.append(tyname(t[1]))
            body = f'(.matchWith (.var {self.slot(b["param"])}) {cs})'
        t = e['type']
        n = len(e['params']) + ('cases' in b)
        for _ in range(n): t = t[2]
        ret = tyname(t, STRINGS)
        return f'{{ name := {q(name)}, params := {lst(params)}, types := {lst(types)}, ret := {ret}, body := {body} }}'

    def note_types(self, p):
        if p['k'] == 'Tpat_var': self.var_types[self.key(p['id'])] = p['type']
        for a in p.get('args', []) or []:
            if isinstance(a, dict): self.note_types(a)

    # ---------- top-level functions
    def function(self, v):
        p = v['pat']; check_node(p)
        if p['k'] != 'Tpat_var': reject('top-level binding pattern')
        k = self.key(p['id'])
        if k in self.globals:
            return self.global_lit(v)
        name, arity = self.functions[k]
        self.bound = set(); self.cur_name = name; self.lam = 0; self.var_types = {}
        e = v['expr']
        if k in getattr(self, 'partials', {}): return self.partial_wrapper(name, v)
        if v.get('tmc') in (True, 'true'):
            if not STRINGS: reject('attributes tail_mod_cons')
            if e['k'] != 'Texp_function': reject('tail_mod_cons function form')
            b = e['body']
            if 'expr' in b: e = dict(e, body=dict(b, expr=tmc_rewrite(b['expr'], p['id'])))
            else: e = dict(e, body=dict(b, cases=[dict(c, body=tmc_rewrite(c['body'], p['id'])) for c in b['cases']]))
        ch = local_chain(e) if STRINGS else None
        if ch is not None:
            # --strings: `let f = let g1 = fun ... in let [rec] g2 = fun ... in <fun ... | gi>`
            # (Base's `lsplit2_exn`, `is_substring_at_gen`): OCaml evaluates the local
            # definitions once, at module initialisation; each is a closure over nothing but
            # the earlier ones (no variable is in scope), so lifting them to top-level
            # functions is the same program. The final `fun` is f; a final identifier gi
            # makes gi itself the function f.
            lets, final = ch
            for x in lets:
                b = x['bindings'][0]
                if final['k'] == 'Texp_ident' and final['id'] == b['pat']['id']:
                    lit = self.local_function(b, None, x['rec'], False, lname=name)
                    self.lifted_defs.remove(lit)
                    out = lit
                else:
                    self.local_function(b, None, x['rec'], False)
            if final['k'] == 'Texp_function': return self.function_lit(name, final, [])
            return out
        if e['k'] == 'Texp_let':
            # let tbl = <literal array via %identity> in fun ... -> ...
            b = e['bindings'][0]
            if e['rec'] or len(e['bindings']) != 1 or b['pat']['k'] != 'Tpat_var': reject('top-level binding form')
            if b['expr']['k'] == 'Texp_array':
                # `let t = [| literals |] in fun ...` (a mutable array no code can reach
                # but this body): accepted when every use of t in the body is the array
                # of a bounds-checked read `t.(i)`, so it is never written or escapes.
                arr = self.read_only_table(b['expr'], b['pat']['id'], e['body'])
            else:
                arr, _ = self.expr(b['expr'])
            if arr.startswith('(.const (.arr'):
                self.arrays[self.key(b['pat']['id'])] = arr
            else:
                # `let x = e in fun ...` with e a call of total translated functions on
                # constants (no parameter in scope): OCaml evaluates e once, at module
                # initialisation; e is total and pure (no raise, no state), so evaluating
                # it at each use (a 0-ary function `f.x`) has the same results.
                if not arr.startswith('(.call ') or not self.closed_total(b['expr']): reject('top-level closure over a non-literal')
                gname = f'{name}.{b["pat"]["id"].rsplit("_", 1)[0]}'
                if gname in self.names: reject('duplicate top-level name')
                self.names.add(gname)
                gk = self.key(b['pat']['id'])
                self.functions[gk] = (gname, 0); self.globals[gk] = gname; self.closure_globals.add(gk)
                ty = tyname(b['expr']['type'])
                self.lifted_defs.append(f'{{ name := {q(gname)}, params := [], types := [], ret := {ty}, body := {arr} }}')
                self.bound = set(); self.var_types = {}
            e = e['body']
        check_node(e)
        if e['k'] != 'Texp_function': reject('top-level function required')
        return self.function_lit(name, e, [])

    def read_only_table(self, a, tid, body):
        vals = []
        for v in a['args']:
            check_node(v)
            if v['k'] == 'Texp_constant' and v['c']['k'] == 'Const_int': vals.append(f'(.int ({v["c"]["v"]}))')
            else: reject('array literal element')
        uses = [0]; reads = [0]
        def walk(n):
            if isinstance(n, dict):
                if n.get('k') == 'Texp_ident' and n.get('id') == tid: uses[0] += 1
                if n.get('k') == 'Texp_apply' and n['head'].get('k') == 'Texp_ident' and self.prim_of(n['head']) == '%array_safe_get' \
                        and len(n['args']) == 2 and n['args'][0].get('k') == 'Texp_ident' and n['args'][0].get('id') == tid \
                        and not any(n.get('labels') or []):
                    reads[0] += 1
                for v in n.values(): walk(v)
            elif isinstance(n, list):
                for v in n: walk(v)
        walk(body)
        if uses[0] != reads[0]: reject('mutable table used other than by a bounds-checked read')
        return f'(.const (.arr {lst(vals)}))'

    def closed_total(self, e):
        """e reads no variable and every function it calls is total."""
        ok = [True]
        def walk(n):
            if isinstance(n, dict):
                if n.get('k') == 'Texp_ident' and n.get('id') not in (None, 'null') and self.key(n['id']) in self.bound: ok[0] = False
                if n.get('k') == 'Texp_apply':
                    h = n['head']; hk = self.chase(self.ident_key(h))
                    pr = self.prim_of(h)
                    if pr is not None: ok[0] &= (pr in PRIMS and PRIMS[pr][2]) or (STRINGS and pr in STRING_PRIMS and STRING_PRIMS[pr][2])
                    elif hk in self.functions: ok[0] &= self.functions[hk][0] in self.total_names
                    else: ok[0] = False
                if n.get('k') == 'Texp_ident' and n.get('id') in (None, 'null'):
                    hk = self.chase(self.ident_key(n))
                    if hk in self.functions and self.functions[hk][1] == 0: ok[0] &= self.functions[hk][0] in self.total_names
                for x in n.values(): walk(x)
            elif isinstance(n, list):
                for x in n: walk(x)
        walk(e); return ok[0]

    def global_lit(self, v):
        name = self.globals[self.key(v['pat']['id'])]
        if HEAP:
            # A top-level value: evaluated once at program start (Program.inits).
            self.bound = set(); self.cur_name = name; self.lam = 0; self.var_types = {}
            body, _ = self.expr(v['expr'])
            return ('#init', name, body)
        self.bound = set(); self.cur_name = name; self.lam = 0; self.var_types = {}
        body, _ = self.expr(v['expr'])
        t = v['expr']['type']
        return f'{{ name := {q(name)}, params := [], types := [], ret := {tyname(t)}, body := {body} }}'

    # ---------- registration
    def register(self, items, sliced, prefix, pathkeys, mainunit, inmod):
        if not hasattr(self, 'printf_keys'): self.printf_keys = set()
        keep_items = []; keep_sliced = []
        for item, it in zip(items, sliced):
            k = item['k']
            if k == 'Tstr_type':
                for d in item['decls']:
                    if ADT and d['ctors'] == 'record': continue
                    if d['ctors'] == 'mrecord':
                        if HEAP: continue
                        reject('type declaration outside slice')
                    if ADT and isinstance(d['ctors'], list) and d['ctors'] and not any(
                            c['gadt'] or c['mutable'] for c in d['ctors']):
                        continue
                    # --heap: a parameterised abbreviation (`type 'a t = 'a Elt.t option ref`):
                    # the translator reads elaborated types only, the abbreviation binds no code.
                    if HEAP and d['ctors'] is None and d['manifest'] not in (None, 'null'): continue
                    if d['params'] != 0: reject('parameterised type')
                    if d['ctors'] == 'record': continue
                    if d['ctors'] is not None and (d['ctors'] == 'other' or not all(c['constant'] for c in d['ctors'])):
                        reject('type declaration outside slice')
                continue
            if k == 'Tstr_primitive':
                if len(item['prims']) != 1: reject('external form')
                for pk in pathkeys: self.paths[pk + '.' + item['name']] = self.key(item['id'])
                self.prim_ids[self.key(item['id'])] = item['prims'][0]
                continue
            if k == 'Tstr_value' and len(item['bindings']) == 1:
                vb = item['bindings'][0]; pe = vb['pat']; e = vb['expr']
                if pe['k'] == 'Tpat_var':
                    src = pe['id'].rsplit('_', 1)[0]
                    key = self.key(pe['id'])
                    if src in PRINTF and self.printf_def(e):
                        self.printf_keys.add(key)
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        continue
                    if e['k'] == 'Texp_ident' and e['path'] in ('Stdlib.Printf.sprintf', 'Stdlib.string_of_int', 'Stdlib.Printf.ksprintf') \
                            and (not INTCONV or (e['id'] is None and e['global'] and e['headname'] == 'Stdlib')):
                        # --intconv: only the real Stdlib's (a slice module may be named Stdlib).
                        if INTCONV and e['path'] == 'Stdlib.Printf.sprintf': self.sprintf_keys.add(key)
                        self.str_keys.add(key)
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        continue
                    if e['k'] == 'Texp_ident' and e.get('prim') not in (None, 'null'):
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        self.prim_ids[key] = e['prim']; continue
                    if e['k'] == 'Texp_ident' and self.chase(self.ident_key(e)) in self.printf_keys:
                        self.printf_keys.add(key)
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        continue
                    if STRINGS and e['k'] == 'Texp_apply' and not e.get('extra') and e['type'] and e['type'][0] == 'arrow':
                        # --strings: `let f = g ~l:c` (a partial application at top level, Base's
                        # `substr_index = substr_index_gen ~case_sensitive:true`): resolved after
                        # registration (after_register), translated as f taking g's omitted
                        # parameters (partial_wrapper).
                        name = prefix + src
                        if name in self.names: reject('duplicate top-level name')
                        self.names.add(name)
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        if not hasattr(self, 'partials'): self.partials = {}
                        self.partials[key] = (self.unit, name, vb, it)
                        continue
                    # --intconv: a top-level function value computed by local lets (Base's
                    # `int64_is_representable_as_int = let min = .. in let max = .. in fun x ->
                    # ..`): a top-level value like the others (evaluated once, in order, when the
                    # program starts: the closure), applied by `.callVal`.
                    intconv_value = INTCONV and e['k'] == 'Texp_let' and e['type'] and e['type'][0] == 'arrow' \
                        and local_chain(e) is None and all(b['expr']['k'] != 'Texp_function' for b in e['bindings'])
                    if e['k'] not in ('Texp_function', 'Texp_ident', 'Texp_let') or intconv_value:
                        name = prefix + src
                        if name in self.names: reject('duplicate top-level name')
                        self.names.add(name)
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        self.functions[key] = (name, 0); self.globals[key] = name
                        self.defs[key] = (self.unit, vb, it)
                        if not hasattr(self, 'global_order'): self.global_order = []
                        self.global_order.append(name)
                        continue
                    if e['k'] == 'Texp_let':
                        name = prefix + src
                        body = e['body']
                        ch = local_chain(e) if STRINGS else None
                        if ch is not None and ch[1]['k'] == 'Texp_ident':
                            body = next(x['bindings'][0]['expr'] for x in ch[0] if x['bindings'][0]['pat']['id'] == ch[1]['id'])
                        elif ch is not None:
                            body = ch[1]
                        if body['k'] != 'Texp_function': reject('top-level function required')
                        if name in self.names: reject('duplicate top-level name')
                        self.names.add(name)
                        for pk in pathkeys: self.paths[pk + '.' + src] = key
                        arity = len(body['params']) + ('cases' in body['body'])
                        self.functions[key] = (name, arity); self.defs[key] = (self.unit, vb, it)
                        continue
            if k == 'Tstr_module' and item['mod']['k'] == 'Tmod_ident' and item['id'] is not None:
                # `module P = M` (a module alias): paths P.f resolve to M.f.
                m = item['mod']
                target = ('global:' + m['path']) if m['global'] == 'true' or m['global'] is True else (self.key(m['head']) + m['path'][len(m['path'].split('.')[0]):])
                self.module_aliases[self.key(item['id'])] = target
                for pk in pathkeys: self.module_aliases[pk + '.' + item['name']] = target
                continue
            keep_items.append(item); keep_sliced.append(it)
        super().register(keep_items, keep_sliced, prefix, pathkeys, mainunit, inmod)

    def printf_def(self, e):
        """Base's `let failwithf fmt = ksprintf (fun s () -> failwith s) fmt` (and
        invalid_argf with invalid_arg): checked structurally on the Typedtree."""
        try:
            if e['k'] != 'Texp_function' or len(e['params']) != 1: return False
            b = e['body']['expr']
            if b['k'] != 'Texp_apply' or not b['head']['path'].endswith('ksprintf'): return False
            lam = b['args'][0]
            body = lam['body']['expr']
            return body['k'] == 'Texp_apply' and body['head']['path'] in ('Stdlib.failwith', 'Stdlib.invalid_arg')
        except (KeyError, IndexError, TypeError):
            return False

    def is_total(self, name):
        """A translated function that cannot raise or fail on any argument of its types:
        decided syntactically on the source, as the least fixpoint over the call graph
        (total = no raise/assert/printf/array read/non-literal division and only total
        callees; recursion is not total). Used only for the evaluation-order check."""
        return name in self.total_names
    def after_register(self):
        # --strings: the arity of each top-level partial application: its head's arity minus
        # the arguments given (in source order, so a head is registered first).
        for key, (unit, name, vb, it) in getattr(self, 'partials', {}).items():
            self.unit = unit
            e = vb['expr']; f = e['head']; check_node(f)
            if f['k'] != 'Texp_ident' or f.get('extra'): reject('top-level partial application head')
            target = self.resolve(f)
            if target is None: reject('top-level partial application head')
            given = sum(1 for a in e['args'] if a.get('k') != 'Omitted')
            if not 0 < given < target[1]: reject('top-level partial application arity')
            # Every parameter of f's type (also those of a function g returns: Base's
            # `substr_replace_first_gen ... = Search_pattern.replace_first ... ~in_:t`, whose
            # `~with_` comes after): f applies g, then the result to the rest. Only full
            # applications of f are accepted (prefix_app rejects a partial one), so no
            # computation is delayed past the point OCaml would run it.
            m = 0; t = e['type']
            while t and t[0] == 'arrow': m += 1; t = t[2]
            if m < target[1] - given: reject('top-level partial application arity')
            self.functions[key] = (name, m); self.defs[key] = (unit, vb, it)
            if not hasattr(self, 'eta_names'): self.eta_names = set()
            self.eta_names.add(name)
        self.compute_total()

    def partial_wrapper(self, name, vb):
        """--strings: `let f = g a ~l:b` with g a translated top-level function of arity n and
        the given arguments constants (bool, int) or top-level functions: f is the function of
        g's omitted parameters calling g with every argument. OCaml evaluates `g a ~l:b` once
        into a closure, the given arguments having no effect, and runs g's body only when the
        closure gets the rest: the same as calling g then."""
        e = vb['expr']; f = e['head']
        target = self.resolve(f)
        es = list(e['args']); labels = list(e.get('labels') or [''] * len(es))
        want = arrow_labels(f['type'])[:target[1]]
        labels = labels + want[len(es):]
        es = es + [{'k': 'Omitted'}] * (len(want) - len(es))
        ordered_es = self.order_args(f['type'], labels, es)
        params = []; args = []
        for i, a in enumerate(ordered_es):
            if a.get('k') == 'Omitted':
                v = self.slot(f'{name}#p{i}'); params.append(f'(.var {v})'); args.append(f'(.var {v})')
                continue
            check_node(a)
            if a.get('extra'): reject('partial application argument')
            if a['k'] == 'Texp_construct' and a['name'] in ('true', 'false') and not a['args']:
                args.append(f'(.const (.bool {a["name"]}))')
            elif a['k'] == 'Texp_constant' and a['c']['k'] == 'Const_int': args.append(self.expr(a)[0])
            elif a['k'] == 'Texp_ident' and self.resolve(a) is not None: args.append(self.expr(a, True)[0])
            elif a['k'] == 'Texp_construct' and a['name'] in ('Some', 'None') and all(
                    b['k'] == 'Texp_constant' and not b.get('extra') for b in a['args']):
                # An optional argument given (`~pos:1`, elaborated to `Some 1`): a constant.
                args.append(self.expr(a)[0])
            else: reject('partial application argument')
        body = f'(.call {q(target[0])} {lst(args)})'
        # The parameters of the function g returns (f's type after g's own).
        m = self.functions[self.key(vb['pat']['id'])][1]
        extra = []
        for i in range(m - len(params)):
            v = self.slot(f'{name}#r{i}'); extra.append(f'(.var {v})')
        if extra: body = f'(.callVal {body} {lst(extra)})'
        params = params + extra
        types = ['.any'] * len(params)
        return f'{{ name := {q(name)}, params := {lst(params)}, types := {lst(types)}, ret := .any, body := {body} }}'

    def chase(self, k):
        # Rewrite a module-alias prefix (`P.f` with `module P = M`), then the base chase.
        for _ in range(8):
            head, sep, rest = k.rpartition('.')
            done = True
            if sep:
                for a, t in self.module_aliases.items():
                    if head == a or head.startswith(a + '.'):
                        k = t + head[len(a):] + '.' + rest; done = False; break
            if done: break
        return super().chase(k)
    def compute_total(self):
        defs = {}
        for k, (unit, v, it) in self.defs.items():
            name = self.functions[k][0]
            defs[name] = v['expr']
        callee = {}
        for k, (name, _) in self.functions.items(): callee[k] = name
        def scan(e, out):
            if isinstance(e, dict):
                kk = e.get('k')
                if kk in ('Texp_assert', 'Texp_try', 'Texp_array', 'Texp_while', 'Texp_for'): out.add('#fail')
                # --heap: allocation and mutation are effects (a "total" function must also be
                # pure: it may be evaluated at each use).
                if kk == 'Texp_setfield' or (kk == 'Texp_record' and mrecord_ty(e.get('type'))): out.add('#fail')
                if kk == 'Texp_apply':
                    h = e['head']
                    pr = self.prim_of(h) if h.get('k') == 'Texp_ident' else None
                    hk = self.chase(self.ident_key(h)) if h.get('k') == 'Texp_ident' else None
                    if pr is not None and STRINGS and pr in STRING_PRIMS:
                        if not STRING_PRIMS[pr][2]: out.add('#fail')
                    elif pr is not None:
                        if pr not in PRIMS or not PRIMS[pr][2]:
                            args = e['args']
                            lit = pr in ('%divint', '%modint') and len(args) == 2 and args[1].get('k') == 'Texp_constant' and args[1]['c'].get('k') == 'Const_int' and int(args[1]['c']['v']) != 0
                            if not lit: out.add('#fail')
                    elif hk in callee: out.add(callee[hk])
                    elif hk in getattr(self, 'printf_keys', set()): out.add('#fail')
                    elif h.get('id') not in (None, 'null'): out.add('#fail')  # local/param call
                    elif h.get('k') != 'Texp_ident': out.add('#fail')  # a computed function value
                    else:
                        name = h['path'].removeprefix('Stdlib.')
                        op = base.OPS.get(name)
                        if op is None or not op[2]: out.add('#fail')
                if kk == 'Texp_let' and e.get('rec'): out.add('#fail')
                if kk == 'Texp_match' and e.get('partial'): out.add('#fail')
                for v in e.values(): scan(v, out)
            elif isinstance(e, list):
                for v in e: scan(v, out)
        uses = {n: set() for n in defs}
        for n, e in defs.items(): scan(e, uses[n])
        total = {n for n in defs if '#fail' not in uses[n]}
        changed = True
        while changed:
            changed = False
            for n in list(total):
                if any(c not in total for c in uses[n] if c != '#fail') or n in uses[n]:
                    total.discard(n); changed = True
        self.total_names = total

    def translate(self):
        for _, tree in self.units:
            if tree.get('soft_attributes') and not STRINGS: reject('attributes ' + ','.join(tree['soft_attributes']))
        self.total_names = set()
        funcs = super().translate()
        if HEAP:
            # Inits in source order (registration order), the functions as before.
            inits = sorted([f for f in funcs if isinstance(f, tuple)], key=lambda f: self.global_order.index(f[1]))
            self.heap_inits = [(n, b) for _, n, b in inits]
            funcs = [f for f in funcs if not isinstance(f, tuple)]
        return funcs + self.lifted_defs

def enable():
    """Widen the base translator's node set for this process (--extended only). The base
    module object is the one ocaml2lhl.py runs as __main__ when invoked as a script."""
    import sys
    for m in (base, sys.modules.get('__main__')):
        if m is not None and hasattr(m, 'HANDLED'):
            m.HANDLED = m.HANDLED | EXT_HANDLED
            base_typename = m.typename
            m.typename = lambda t, fnok=False, strok=False, _b=base_typename: tyname(t, fnok) if (enum_ty(t) or t in (['array', ['int']], ['iarray', ['int']]) or t == ['string'] or (t and t[0] == 'record') or (ADT and t and (t[0] == 'adt' or (t[0] == 'list' and t != ['list', ['int']]))) or (t and t[0] == 'option' and t != ['option', ['int']]) or (HEAP and t and (t[0] in ('mrecord', 'openpoly') or t == ['exn'])) or (STRINGS and t and t[0] in ('char', 'bytes', 'array', 'polyvariant')) or (INTCONV and t and len(t) == 1 and t[0] in INT_WIDTH)) else _b(t, fnok, strok)
            m.Translator.INT_LITERAL = r'-?(?:[0-9][0-9_]*|0x[0-9a-fA-F][0-9a-fA-F_]*)'
            # Library names run longer than the base bound (a size bound, not semantic).
            m.Translator.NAME_MAX = 64

def census_ext(tree):
    for name in tree['census']:
        if name not in base.CLASSIFICATION: raise RuntimeError('unclassified census constructor: ' + name)
        if base.CLASSIFICATION[name][0] != 'handled' and name not in EXT_CENSUS and not (CLOSURES and name == 'typedtree.arg_or_omitted.Omitted') \
                and not (ADT and name in ADT_CENSUS) and not (HEAP and name in HEAP_CENSUS) \
                and not (STRINGS and name in STRINGS_CENSUS) and not (INTCONV and name in INTCONV_CENSUS):
            reject(name.rsplit('.', 1)[1] + ' (' + name + ')')
