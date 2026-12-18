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

"""Mutants of the C slice for `tools/langmutate.py`: each is a deliberate bug in the
interpreter, the library models or the frontend, as (id, file relative to the
repository, old text, new text); `old` must occur exactly once in the file."""

F = "Languages/C/Frontend/c2lhl.py"

# (id, file, old, new)
MUTANTS = [
    # C17 <<: a signed negative left operand is defined (C++20's rule) instead
    # of undefined (`handwritten/shifts.c` shl [-1,1], s8shl [-1,1]).
    ("lib-shl-negative-defined", "Languages/C/Lib/Std.lean",
     "(if a < 0 then none else checked k (a * 2 ^ b.toNat))",
     "checked k (a * 2 ^ b.toNat)"),
    # C17 <<: a signed result that is not representable wraps (`shifts.c`
    # shl [1,31], lshl [1,63], i128shl [1,127]).
    ("lib-shl-signed-wraps", "Languages/C/Lib/Std.lean",
     "(if a < 0 then none else checked k (a * 2 ^ b.toNat))",
     "(if a < 0 then none else some (k.wrap (a * 2 ^ b.toNat)))"),
    # The count bound off by one (`shifts.c` ushl [1,32], u128shl [1,128]).
    ("lib-shl-count-width", "Languages/C/Lib/Std.lean",
     "if b < 0 || b ≥ k.width then none\n  else if k.signed",
     "if b < 0 || b > k.width then none\n  else if k.signed"),
    # A case argument of a non-int integer type read as int (`int_types.c`
    # uadd [4294967295,1] is malformed then, an error, not an agreement).
    ("run-integer-as-i32", "Languages/C/Semantics/Run.lean",
     "  | _ + 1, .integer k, .int z => if k.inRange z then some (.int k z) else none",
     "  | _ + 1, .integer k, .int z => if IntKind.i32.inRange z then some (.int .i32 z) else none"),
    # A compound assignment stores the promoted result without converting it
    # back (`int_types.c` div_u8, `shifts.c` shl_assign_u8: a u8 place holds
    # an int, so the next read or the printed value differs).
    ("fe-compound-no-convert-back", F,
     "    code = conv_to(k, lk, binop_code(COMPOUND_OPS[op], conv_to(lk, k, r), rhs))",
     "    code = conv_to(lk, lk, binop_code(COMPOUND_OPS[op], conv_to(lk, k, r), rhs))"),
    # ++ on a narrow type without the promotion: unsigned char wraps the same,
    # but short 32767 + 1 becomes undefined (`int_types.c` inc_short [32767]).
    ("fe-incr-no-promotion", F,
     "        pk = promoted(k)\n",
     "        pk = k\n"),
    # Integer conversions dropped (a value keeps its kind): `to_u8 [-1]` returns
    # -1 at kind i32 (`int_types.c`).
    ("fe-integral-cast-dropped", F,
     "            return merge(conv_to(k, j, e.code), to, [e])",
     "            return merge(e.code, to, [e])"),
    # The constant folder's conversion to a narrower kind does not wrap
    # (`tables.c` mask [4,..] of `(uint32_t)-2`, fold [3] of `(signed char)200`).
    ("fe-const-cast-no-wrap", F,
     "            return kind_of(t), (z - lo) % (hi - lo + 1) + lo",
     "            return kind_of(t), z"),
    # The constant folder's division floors instead of truncating (`tables.c`
    # fold [0] of -7 / 2 and fold [1] of -7 % 2).
    ("fe-const-div-floor", F,
     "        q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)   # truncating",
     "        q = a // b"),
    # The constant folder accepts a signed << into the sign bit
    # (`reject/static_const_shift_sign.c`).
    ("fe-const-shl-sign", F,
     "        if signed and a < 0:\n            return None\n        return fit(a << b)",
     "        if signed and a < 0:\n            return None\n        return (a << b) % (hi + 1) if not signed else ((a << b) - lo) % (hi - lo + 1) + lo"),
    # An unsigned literal converted to a signed type is accepted
    # (`reject/literal_long.c`, `return_unsigned_literal.c`).
    ("fe-literal-narrowing-off", F,
     "    if n.get(\"kind\") != \"ImplicitCastExpr\" or to_kind[0] != \"i\":\n        return",
     "    return"),
    # A typedef in the headers outside the admitted table is accepted at its
    # desugared type (`reject/typedef_wchar.c`, `typedef_max_align.c`).
    ("fe-typedef-any-header", F,
     "            if name in ALL_TYPEDEFS:\n                reject(",
     "            if False:\n                reject("),
    # A program's typedef of a struct is not resolved through: the desugared
    # type check then finds `pair` outside the slice (`handwritten/typedefs.c`
    # rejected unexpectedly). And a typedef of an array is admitted
    # (`reject/typedef_array.c`).
    ("fe-typedef-target-any", F,
     "    if not TYPEDEF_TARGET.fullmatch(qt):\n        reject(",
     "    if not TYPEDEF_TARGET.fullmatch(qt) and False:\n        reject("),
    # A _Bool used as an int where clang's AST has no promotion (an array index)
    # reads as 0 instead of 0 or 1 (`handwritten/bool_subscript.c`: a[b] with b
    # true reads a[0]).
    ("fe-bool-index-zero", F,
     '    if e.rep in (("pbool",), ("bool",)):\n        return f"(.conv .i32 {e.code})"\n    if e.rep == ("int",):\n        return e.code\n    raise RuntimeError(f"internal: {e.rep} used as int")',
     '    if e.rep == ("pbool",):\n        return f"(.conv .i32 {e.code})"\n    if e.rep == ("bool",):\n        return lit_int(0)\n    if e.rep == ("int",):\n        return e.code\n    raise RuntimeError(f"internal: {e.rep} used as int")'),
    # Out-parameters: no copy-out, the caller keeps its value
    # (`handwritten/out_params.c` leap, swaps, accumulate: the written values
    # are lost).
    ("fe-out-no-copy-back", F,
     '            self.hoisted.append(f"(.assign {pl} {ext(v) if ext else v})")',
     '            pass'),
    # The aliasing check off: `both(&a, &a)` is accepted
    # (`reject/out_twice.c`, `out_read_beside.c`).
    ("fe-out-alias-unchecked", F,
     "        if mentions_outside(top, root, arg):",
     "        if False:"),
    # A hoisted call allowed in a loop condition: run once before the loop
    # (`reject/out_loop_cond.c`).
    ("fe-out-hoist-anywhere", F,
     "        if not self.hoist_ok or self.loop_cond or self.cond_rhs:\n            reject(f\"a call with {what}",
     "        if False:\n            reject(f\"a call with {what}"),
    # A null argument admitted (`reject/out_null_arg.c`).
    ("fe-out-null-admitted", F,
     '            if x.get("kind") == "ImplicitCastExpr" and x.get("castKind") == "NullToPointer":',
     '            if False:'),
    # Bit-field stores do not wrap to the width (`handwritten/bitfields.c`
    # set_year [65536], incr, mk [65536,16,32,2]).
    ("fe-bitfield-no-wrap", F,
     "    if bf is None or bf[0] == 32:\n        return code",
     "    if True:\n        return code"),
    # A signed bit-field wraps as unsigned (`bitfields.c` set_dst [2],
    # one_bit [1], mk [-1,-1,-1,-3]).
    ("fe-bitfield-signed-as-unsigned", F,
     "    if not signed:\n        return masked",
     "    if True:\n        return masked"),
    # The folder's bit-field constant not wrapped (`bitfields.c` consts [1]).
    ("fe-bitfield-const-no-wrap", F,
     "    z = bitfield_value(bf, z)\n",
     ""),
    # C17 7.1.3: a leading underscore rejected in every scope again
    # (`handwritten/underscore_names.c` rejected unexpectedly).
    ("fe-underscore-every-scope", F,
     'under = bool(re.match(r"_[A-Z_]", name) or (file_scope and name.startswith("_")))',
     'under = bool(re.match(r"_[A-Z_]", name) or name.startswith("_"))'),
    # `_X` and `__x` admitted at block scope (`reject/underscore_upper_local.c`,
    # `underscore_double_local.c`, `underscore_double_param.c`).
    ("fe-underscore-upper-allowed", F,
     'under = bool(re.match(r"_[A-Z_]", name) or (file_scope and name.startswith("_")))',
     'under = bool(file_scope and name.startswith("_"))'),
    # An unsigned literal in a constant initializer of a signed type rejected
    # again (`handwritten/const_unsigned_literal.c` rejected unexpectedly).
    ("fe-const-unsigned-literal-rejected", F,
     "            literal_narrowing(n, kind_of(t), unsigned_ok=True)",
     "            literal_narrowing(n, kind_of(t))"),
    # Any literal admitted in a constant initializer, a wider signed one too
    # (`reject/static_const_long_literal.c`, `static_const_ulong_in_table.c`).
    ("fe-const-signed-literal-admitted", F,
     "    if unsigned_ok and INT_KINDS[qt][0] == \"u\":",
     "    if unsigned_ok:"),
    # An unsigned literal assigned to or initializing a signed object rejected
    # again (`handwritten/assigned_unsigned_literal.c` rejected unexpectedly).
    ("fe-assigned-unsigned-literal-rejected", F,
     "                literal_narrowing(n, k, unsigned_ok=True, fits_bits=int(k[1:]))",
     "                literal_narrowing(n, k)"),
    # An assigned unsigned literal whose value does not fit the target's width
    # admitted (`reject/assign_unsigned_literal_wide.c`,
    # `assign_ulong_literal_to_int.c`).
    ("fe-assigned-unsigned-literal-any-value", F,
     "        if z is not None and z < 2 ** fits_bits:",
     "        if True:"),
    # The same object as an in- and an out-argument admitted whatever the
    # callee does (`reject/inout_*.c`, `out_in_and_out.c`).
    ("fe-inout-any-callee", F,
     "    if contains_kind(body, \"GotoStmt\") or {pin, pout} & set(g.aliases.values()):",
     "    prog.written[key] = True\n    return True\n    if contains_kind(body, \"GotoStmt\") or {pin, pout} & set(g.aliases.values()):"),
    # A write in an earlier statement than a read not a conflict
    # (`reject/inout_swap_fields.c`, `inout_read_after_pass.c`).
    ("fe-inout-order-ignored", F,
     "            if wu < ru or (wu == ru and not wtop):",
     "            if wu == ru and not wtop:"),
    # A write inside an expression treated as the statement's own store
    # (`reject/inout_compound_inside.c`).
    ("fe-inout-inner-write-top", F,
     "                writes.append((u, loops, path, q is top))",
     "                writes.append((u, loops, path, True))"),
    # Every loop's iterations taken as disjoint (`reject/inout_shifted_index.c`,
    # `inout_while_loop.c`, `inout_nested_loops.c`, `inout_read_in_condition.c`).
    ("fe-inout-loops-disjoint", F,
     "            if shared and not (len(shared) == 1 and iteration_distinct(rp, wp, next(iter(shared)))):",
     "            if False:"),
    # A counter written in the body still a counter (`reject/inout_counter_written.c`).
    ("fe-inout-counter-any-use", F,
     "            if par is None or par.get(\"castKind\") != \"LValueToRValue\":\n                return None\n    return k",
     "            pass\n    return k"),
    # A file-scope counter taken as a counter (`reject/inout_global_counter.c`:
    # a callee in the body sets it back and replays an index).
    ("fe-inout-counter-global", F,
     "    if not any(d.get(\"id\") == k and not d.get(\"storageClass\") for d in walk_kind(body, \"VarDecl\")):\n        return None\n",
     ""),
    # Pointer walks (README "Pointer walks", `handwritten/pointer_index.c`):
    # the offset of a walked pointer ignored (`fill_at [2, 2]`, `from_mid`).
    ("fe-walk-offset-ignored", F,
     "            off = f\"(.bin .add {off} (.conv .i128 {idx}))\"",
     "            off = f\"(.conv .i128 {idx})\""),
    # Forming a pointer outside its array not undefined (`fill_at [0, 5]`,
    # `[0, -1]`: no access, but `&a[5]` is undefined, C17 6.5.6p8).
    ("lib-ptr-off-unchecked", "Languages/C/Lib/Std.lean",
     "  if 0 ≤ o ∧ o ≤ len then some o else none",
     "  some o"),
    # One past the end not a valid pointer (`fill_at [0, 4]` becomes ub).
    ("lib-ptr-off-no-one-past", "Languages/C/Lib/Std.lean",
     "  if 0 ≤ o ∧ o ≤ len then some o else none",
     "  if 0 ≤ o ∧ o < len then some o else none"),
    # The walked array not copied back to the caller (`fill_at`, `scalar`).
    ("fe-walk-no-copy-out", F,
     "            self.hoisted.append(f\"(.assign {pl} {ext(v) if ext else v})\")",
     "            self.hoisted.append(f\"(.assign {pl} {v})\" if not ext else \".skip\")"),
    # A member array passed for a walked pointer (`reject/walk_member_array.c`,
    # `walk_field_address.c`, `walk_union_member.c`, `walk_through_pointer.c`).
    ("fe-walk-any-object", F,
     "    if not ref or ref.get(\"kind\") not in (\"VarDecl\", \"ParmVarDecl\") or ref.get(\"id\") in prog.globals or \\\n            ref.get(\"id\") in prog.mglobals or ref.get(\"id\") in f.modes:\n        reject(why)",
     "    if False:\n        reject(why)"),
    # An unsigned __int128 index admitted: it wraps into the i128 offset
    # (`reject/walk_u128_index.c`, `walk_u128_offset.c`).
    ("fe-walk-u128-index", F,
     "        if kind_of(i.rep) == \"u128\":\n            reject(",
     "        if False:\n            reject("),
    # A pointer formed by a walk not checked against its object: `&a[k]`,
    # `p++` and `p += k` share `ptr_off` (`pointer_index.c` fill_at [0, 5],
    # [0, -1]; a step's own check is invisible to every build, DIVERGENCES 12).
    ("fe-walk-ptr-off-unchecked", F,
     "    return f'(.lib \"c::ptr_off\" [{arr}, {off}])'",
     "    return off"),
    # *p++ reads the element at the new offset (`pointer_walk.c` abs_block).
    ("fe-walk-postfix-as-prefix", F,
     "        if step.get(\"isPostfix\"):\n            self.hoisted.append(f\"(.decl {tmp} (.field (.var {s}) 1))\")",
     "        if False:\n            self.hoisted.append(f\"(.decl {tmp} (.field (.var {s}) 1))\")"),
    # p -= k steps forward (`pointer_walk.c` skipped).
    ("fe-walk-minus-as-plus", F,
     "        if k is not None and op == \"-=\":\n            delta = f\"(.neg {delta})\"",
     "        pass"),
    # In place without the lockstep order (`reject/walk_in_place_*.c`).
    ("fe-walk-in-place-any-order", F,
     "            if nr < nw:\n                return False\n    prog.written[key] = True",
     "            pass\n    prog.written[key] = True"),
    # In place with a read in a nested statement (`reject/walk_in_place_cond_read.c`).
    ("fe-walk-in-place-cond-read", F,
     "        if blk is None or top.get(\"kind\") not in (\"DeclStmt\", \"BinaryOperator\"):\n            return False",
     "        if blk is None:\n            return False"),
    # In place with *++out (`reject/walk_in_place_prefix_write.c`).
    ("fe-walk-in-place-prefix-write", F,
     "            if not step.get(\"isPostfix\"):\n                return False   # `*++out` writes ahead of the elements read",
     "            pass"),
    # In place at different offsets (`reject/walk_in_place_shifted.c`).
    ("fe-walk-in-place-any-offset", F,
     "                    (walk_in_place(self.prog, callee_fn, i, j) and walk_codes.get(i) is not None and\n                     walk_codes.get(i) == walk_codes.get(j)",
     "                    (walk_in_place(self.prog, callee_fn, i, j)"),
    # The in-place exception dropped (`pointer_walk.c` abs_in_place rejected).
    ("fe-walk-in-place-none", F,
     "    if len(blocks) != 1 or not writes:\n        return False",
     "    if True:\n        return False"),
    # The analysis rejecting everything (`handwritten/in_out_same_object.c`
    # rejected unexpectedly).
    ("fe-inout-none", F,
     "    prog.written[key] = True\n    return True\n\n\ndef walk_kind",
     "    return False\n\n\ndef walk_kind"),
    # `register` admitted on any object (`reject/register_array.c`,
    # `register_struct.c`).
    ("fe-register-any-type", F,
     "    if t is None or not (kind_of(t) or t == (\"bool\",)):\n        reject(f\"register",
     "    if False:\n        reject(f\"register"),
    # `register` rejected again (`handwritten/register_storage.c`).
    ("fe-register-rejected", F,
     "    if d.get(\"storageClass\") != \"register\":\n        reject(f\"storage class",
     "    if True:\n        reject(f\"storage class"),
    # A const pointer parameter rejected again
    # (`handwritten/const_pointer_params.c`).
    ("fe-const-pointer-param-rejected", F,
     '    if not m or m.group(2) not in ("", "const"):',
     '    if not m or m.group(2):'),
    # `__builtin_expect(e, c)` taken as `c` (`handwritten/builtin_expect.c`
    # cdiv, value, loop).
    ("fe-expect-second-arg", F,
     "            reject(f\"__builtin_expect with an expected value other than an integer literal ({line_of(n)})\")\n        return self.expr(args[0])",
     "            reject(f\"__builtin_expect with an expected value other than an integer literal ({line_of(n)})\")\n        return self.expr(args[1])"),
    # Any expected value admitted, its effects dropped
    # (`reject/builtin_expect_call.c`, `builtin_expect_variable.c` accepted).
    ("fe-expect-any-hint", F,
     "        if c.get(\"kind\") != \"IntegerLiteral\":\n            reject(f\"__builtin_expect",
     "        if False:\n            reject(f\"__builtin_expect"),
    # A const by-value parameter rejected again
    # (`handwritten/const_value_params.c`).
    ("fe-const-value-param-rejected", F,
     "            t = parse_type(pqt, prog.structs, where, allow_const=True)\n        params.append",
     "            t = parse_type(pqt, prog.structs, where)\n        params.append"),
    # Any qualified pointer parameter admitted (`reject/restrict_pointer_param.c`,
    # `volatile_const_pointer_param.c`).
    ("fe-qualified-pointer-param-any", F,
     '    if not m or m.group(2) not in ("", "const"):',
     '    if not m:'),
    # A negated constant still taken as an operation that may fail
    # (`handwritten/negated_constant_beside_call.c` rejected).
    ("fe-neg-const-risky", F,
     "                if lo <= z <= hi:\n                    return Ex(f\"(.neg {e.code})\", t, const=z)",
     "                pass"),
    # Any negated constant taken as safe, -INT_MIN too
    # (`reject/neg_int_min_beside_call.c`).
    ("fe-neg-const-no-range", F,
     "                if lo <= z <= hi:\n                    return Ex(f\"(.neg {e.code})\", t, const=z)",
     "                return Ex(f\"(.neg {e.code})\", t, const=z)"),
    # An assignment admitted anywhere in an expression
    # (`reject/cond_assign_in_return.c`).
    ("fe-assign-anywhere", F,
     "        if not (self.cond_assign and self.hoist_ok):",
     "        if False:"),
    # A loop condition's assignment run once, before the loop
    # (`handwritten/assign_in_condition.c` first_nonzero_digit, narrow).
    ("fe-cond-assign-loop-once", F,
     "        test = f\"(.ite {c} .skip .brk)\"\n        return f\"(.loop (.lit (.bool true)) (.block [{', '.join(pre + [test, body])}]) {step})\"",
     "        return f\"(.block [{', '.join(pre)}, (.loop {c} {body} {step})])\""),
    # An assignment inside a condition does not assign for the definite
    # assignment analysis (`handwritten/assign_in_condition.c` rejected).
    ("fe-cond-assign-not-assigning", F,
     "                    inner_assigned |= (a2 - a) | (d or set())",
     "                    inner_assigned |= set()"),
    # The overflow builtins store the exact value instead of the wrapped one
    # (`handwritten/overflow_builtins.c` add_flag, to_unsigned; Tests/Overflow).
    ("lib-overflow-no-wrap", "Languages/C/Lib/Std.lean",
     "  (!k.inRange z, k.wrap z)",
     "  (!k.inRange z, z)"),
    # The overflow flag checked against the operands' kind, not the result's
    # (`handwritten/overflow_builtins.c` mixed, to_unsigned).
    ("lib-overflow-flag-operand-kind", "Languages/C/Lib/Std.lean",
     "  | \"c::sub_overflow\", [.int _ a, .int _ b, .int k _] =>\n    let (o, z) := overflowOp k (a - b)",
     "  | \"c::sub_overflow\", [.int ka a, .int _ b, .int k _] =>\n    let (o, z) := (!ka.inRange (a - b), k.wrap (a - b))"),
    # The result's write dropped (`handwritten/overflow_builtins.c`).
    ("fe-overflow-no-store", F,
     "        self.hoisted.append(f\"(.assign {pl} (.field (.var {tmp}) 1))\")",
     "        pass"),
    # The result read beside the builtin admitted
    # (`reject/overflow_result_read_beside.c`).
    ("fe-overflow-roots-unchecked", F,
     "        self.out_roots.append((root, {id(args[2]), id(args[0]), id(args[1])}))",
     "        pass"),
    # Any use of a returned out-parameter pointer admitted
    # (`reject/ret_ptr_arrow.c`, `ret_ptr_null_test.c`, `ret_ptr_comma.c`).
    ("fe-ret-ptr-any-use", F,
     "        if not ok:\n            why = \"only discarded, tested against null, or\" if g.ret_null",
     "        if False:\n            why = \"only discarded, tested against null, or\" if g.ret_null"),
    # A pointer result that is not an out-parameter admitted
    # (`reject/ret_ptr_other_type.c`).
    ("fe-ret-ptr-any-value", F,
     "        if pid not in ids:\n            reject(f\"pointer type {f.ret_ptr_type_text} (result of {f.name}): other than its out-parameter ({line_of(r)})\")\n        found.add",
     "        if pid not in ids:\n            continue\n        found.add"),
    # The returned parameter's copy-out dropped at `return p;`
    # (`handwritten/return_out_param.c`).
    ("fe-ret-ptr-no-copy-out", F,
     "                return out_return(self.ctx, flag)\n",
     "                return \"(.ret (some (.mkRecord \\\"$out\\\" [(.lit .unit)] )))\"\n"),
    # Uninitialised locals: the definite-assignment check off (every
    # `reject/uninit_*.c` read is accepted).
    ("fe-uninit-unchecked", F,
     "    for name in prog.order:\n        check_assigned(prog, prog.funcs[name])\n",
     ""),
    # An `if` without `else` counts as assigning (`reject/uninit_conditional.c`).
    ("fe-uninit-if-no-else-assigns", F,
     "            e = st(inner[2], a) if n.get(\"hasElse\") else a\n",
     "            e = st(inner[2], a) if n.get(\"hasElse\") else t\n"),
    # A loop body counts as run at least once (`reject/uninit_while_body.c`,
    # `uninit_for_body.c`).
    ("fe-uninit-loop-runs", F,
     "            _, brks, _ = loop(lambda s: st(kid(n, 1), s), a)\n            return meet(brks if const_true(c) else [a] + brks)",
     "            b, brks, _ = loop(lambda s: st(kid(n, 1), s), a)\n            return meet(brks if const_true(c) else [b] + brks)"),
    # `break` paths ignored at a loop's exit (`reject/uninit_break_path.c`).
    ("fe-uninit-break-ignored", F,
     "            loops[-1][0].append(a)\n",
     "            pass\n"),
    # `continue` paths ignored before a loop's step or do condition
    # (`reject/uninit_continue_step.c`, `uninit_do_continue.c`).
    ("fe-uninit-continue-ignored", F,
     "            loops[-1][1].append(a)\n",
     "            pass\n"),
    # `abort();` treated as returning: `handwritten/uninit_locals.c` pick is
    # rejected unexpectedly.
    ("fe-uninit-abort-returns", F,
     "        if k == \"CallExpr\" and is_abort(n, prog):\n",
     "        if False:\n"),
    # An inline function with external linkage admitted as an internal one
    # (`reject/inline_extern.c`, `inline_extern_decl.c`).
    ("fe-inline-extern-admitted", F,
     "        if n[\"name\"] not in static_names:\n",
     "        if False:\n"),
    # sizeof ignores the padding of struct fields (`handwritten/sizeof.c`
    # s_structs, s_arrays, s_exprs, const_init).
    ("fe-sizeof-no-padding", F,
     "            off = (off + a - 1) // a * a + s",
     "            off = off + s"),
    # sizeof of an operand with side effects admitted (`reject/sizeof_call.c`,
    # `sizeof_incr.c`, `sizeof_assign.c`).
    ("fe-sizeof-side-effects", F,
     "                reject(f\"sizeof of an expression with side effects ({where})\")",
     "                pass"),
    # __builtin_clz of zero defined as the width (O0's answer for ctz) instead
    # of undefined (`handwritten/builtins.c` clz32 [0], clz64 [0], norm_shift [0]).
    ("lib-clz-zero-defined", "Languages/C/Lib/Std.lean",
     "  if z ≤ 0 then none else some ((k.width : Int) - 1 - (Nat.log2 z.toNat : Int))",
     "  if z ≤ 0 then some k.width else some ((k.width : Int) - 1 - (Nat.log2 z.toNat : Int))"),
    # __builtin_clzl counted in 32 bits (`builtins.c` clz64 [1], norm_shift).
    ("lib-clz-width-32", "Languages/C/Lib/Std.lean",
     "some ((k.width : Int) - 1 - (Nat.log2 z.toNat : Int))",
     "some ((32 : Int) - 1 - (Nat.log2 z.toNat : Int))"),
    # __builtin_ctz of zero defined (`builtins.c` ctz32 [0], ctz64 [0]).
    ("lib-ctz-zero-defined", "Languages/C/Lib/Std.lean",
     "  if z ≤ 0 then none else some (go z.toNat 0 128)",
     "  if z ≤ 0 then some 0 else some (go z.toNat 0 128)"),
    # __builtin_clzll mapped to the ctz entry (`builtins.c` clzll [255],
    # log2_floor).
    ("fe-builtin-table", F,
     '"__builtin_clzll": ("c::clz", "u64")',
     '"__builtin_clzll": ("c::ctz", "u64")'),
    # Every enum type compatible with int (`handwritten/enums.c` level_gt_m1,
    # to_level [-1], level_dec [0], next_color [4294967295] differ).
    ("fe-enum-always-int", F,
     '    und = "int" if min(vals) < 0 else "unsigned int"',
     '    und = "int"'),
    # The first implicit enumerator 1, not 0 (`enums.c` consts, next_color,
    # mk, item_key). (A wrong implicit value referenced by a later
    # initializer is caught by the comparison with clang's evaluation.)
    ("fe-enum-first-one", F,
     "    nxt, vals = 0, []",
     "    nxt, vals = 1, []"),
    # switch without fallthrough: only the entry item runs (`switch.c` fall [1]).
    ("fe-switch-no-fallthrough", F,
     'run = [f"(.ite (.cmp .le (.var {ki}) {lit_int(i)}) {c} .skip)"',
     'run = [f"(.ite (.cmp .eq (.var {ki}) {lit_int(i)}) {c} .skip)"'),
    # A continue in a switch body leaves only the switch (`switch.c` in_loop,
    # do_switch).
    ("fe-switch-continue-as-break", F,
     '        if t == "loop":\n            return ".cont"',
     '        if True:\n            return ".brk" if t != "loop" else ".cont"'),
    # Case constants not converted to the controlling type (`switch.c`
    # unsigned_switch [4294967295]: case -1 on unsigned).
    ("fe-switch-case-no-convert", F,
     "    lo, hi = kind_range(k)\n    return (z - lo) % (hi - lo + 1) + lo",
     "    lo, hi = kind_range(k)\n    return z"),
    # A const pointer parameter written through a cast stays an in-parameter
    # (no copy-out): the caller never sees the write (`const_cast_away.c`
    # julian, touched, touched_scalar).
    ("fe-cast-away-no-copy-out", F,
     "        if f.modes[pid] == \"in\":\n            f.cast_away.add(pid)\n            f.modes[pid] = \"out\"",
     "        if f.modes[pid] == \"in\":\n            f.cast_away.add(pid)"),
    # A const pointer passed on to such a parameter is not made an
    # out-parameter in turn (`const_cast_away.c` julian, day_of_week).
    ("fe-cast-away-not-transitive", F,
     "                        f.modes[root] = \"out\"\n                        f.cast_away.add(root)\n                        changed = True",
     "                        f.cast_away.add(root)"),
    # A callee's writes to a global not copied back to the caller
    # (`globals.c` flags_after, sticky, counted).
    ("fe-global-no-copy-out", F,
     "            self.hoisted.append(f\"(.assign (.var {self.slots[gid]}) (.field (.var {t}) {len(outs) + 1 + j}))\")",
     "            pass"),
    # A global without an initializer not zero (`globals.c` initial_state,
    # histogram).
    ("fe-global-zero-init", F,
     "        val = zero_val(t, prog.structs)\n    prog.mglobals",
     "        val = f\"(.int .{kind_of(t)} 1)\" if kind_of(t) else zero_val(t, prog.structs)\n    prog.mglobals"),
    # Writes through a callee's callee not propagated (`globals.c` sticky:
    # raise_flags under shift_round).
    ("fe-global-writes-not-transitive", F,
     "                if not uses[g] <= uses[name] or not writes[g] <= writes[name]:\n                    uses[name] |= uses[g]\n                    writes[name] |= writes[g]",
     "                if not uses[g] <= uses[name]:\n                    uses[name] |= uses[g]"),
    # A member write of a struct local counts for the whole struct
    # (`reject/uninit_struct_partial_return.c`, `uninit_struct_member_first.c`
    # are accepted, their indeterminate member read).
    ("fe-uninit-struct-member-whole", F,
     "            return {(d, lf) for lf in struct_leaves[d] if lf[:len(path)] == path}",
     "            return {(d, lf) for lf in struct_leaves[d]}"),
    # Union bytes read big endian (`unions.c` join, high_word, halves).
    ("lib-union-big-endian", "Languages/C/Lib/Std.lean",
     "      pure (do let x ← x; let r ← r; pure (x + 256 * r))",
     "      pure (do let x ← x; let r ← r; pure (r + 256 ^ rest.length * x))"),
    # A union read not wrapped to the member's kind: a signed member read as
    # its unsigned bytes (`unions.c` as_signed [4294967295], signed_byte).
    ("lib-union-no-wrap", "Languages/C/Lib/Std.lean",
     "  | some (some z) => .ok (some (k.wrap z))",
     "  | some (some z) => .ok (some z)"),
    # A struct member's field offsets ignored (`unions.c` join: high at 0).
    ("fe-union-struct-offset", F,
     "        out[fname] = (k, off)\n",
     "        out[fname] = (k, 0)\n"),
    # A union array index not checked (`unions.c` index_out [1,4]).
    ("lib-union-index-unchecked", "Languages/C/Lib/Std.lean",
     "    if 0 ≤ i ∧ i < n then pure (.int .i64 (i * esz)) else throw (.ub \"union array index out of range\")",
     "    pure (.int .i64 (i * esz))"),
    # Reserved names of the program's own declarations admitted without the
    # `// lhl-implementation` line (`reject/reserved_own_no_marker.c`).
    ("fe-reserved-own-no-marker", F,
     "    if under and own and IMPLEMENTATION[0]:",
     "    if under and own:"),
    # The compiler's keywords and builtins not probed (`reject/reserved_own_builtin_tag.c`).
    ("fe-reserved-own-no-probe", F,
     "        if name in reserved_probe():",
     "        if False:"),
    # The headers' identifier tokens not checked (`reject/reserved_own_header_token.c`).
    ("fe-reserved-own-no-tokens", F,
     '        if name in library_names() or (what != "field" and name in library_tokens()):',
     "        if name in library_names():"),
    # The link's symbols not checked (`reject/reserved_own_link_*.c`: the startup
    # code calls an own `__gmon_start__`; `_init` does not link).
    ("fe-reserved-own-no-link", F,
     '        if what == "function" and name in link_symbols():',
     "        if False:"),
    # Pointer fields' uses not checked (`reject/ptr_field_read.c`,
    # `ptr_field_sizeof.c`: the read reaches the translator, the sizeof is
    # translated).
    ("fe-ptr-field-use-unchecked", F,
     "    if not PTR_FIELDS:\n        return\n    stack = list(own)",
     "    return\n    stack = list(own)"),
    # A pointer field's placeholder sized as 4 bytes, not the target's 8
    # (`handwritten/unused_pointer_field.c` sizes []).
    ("fe-ptr-field-size", F,
     '    if t[0] == "ptrfield":\n        return 8, 8',
     '    if t[0] == "ptrfield":\n        return 4, 4'),
    # `(void)e;` not evaluating `e` (`handwritten/void_casts.c` discard_ub
    # [2147483647], discard_div [1,0], discard_result [-1] lose their EXC).
    ("fe-void-cast-skips", F,
     '        e = self.ctx.expr(x)\n        return f"(.eval {e.code})"',
     '        e = self.ctx.expr(x)\n        return ".skip"'),
    # A comma expression's value is the left operand's (`handwritten/comma.c`
    # value, nested, widen differ).
    ("fe-comma-left-value", F,
     """[{a.code}, {b.code}]) 1)', b.rep, [a, b])""",
     """[{a.code}, {b.code}]) 0)', b.rep, [a, b])"""),
    # A comma expression drops its left operand (`comma.c` left_ub
    # [2147483647], calls [-1], void_left [13] lose their EXC).
    ("fe-comma-left-dropped", F,
     """        return merge(f'(.field (.mkRecord "$comma" [{a.code}, {b.code}]) 1)', b.rep, [a, b])""",
     """        return merge(b.code, b.rep, [a, b])"""),
    # A comma statement's left operand that is not an effect skipped
    # (`comma.c` discard_stmt [2147483647]).
    ("fe-comma-stmt-discard-skipped", F,
     '        return self.hoisting(x, lambda: f"(.eval {self.ctx.expr(x).code})")',
     '        return ".skip"'),
    # check_assigned reads a comma statement's right operand before the left's
    # assignment (`comma.c` assigned_left rejected unexpectedly).
    ("fe-comma-uninit-order", F,
     "            cur = st(kid(n, 0), a)\n            return None if cur is None else st(kid(n, 1), cur)",
     "            cur = st(kid(n, 1), a)\n            return None if cur is None else st(kid(n, 0), cur)"),
    # Static const objects looked up by name, not by declaration: a block's
    # table and a file-scope or other block's table of the same name are
    # confused (`handwritten/static_const_locals.c` month_days reads the
    # file-scope days[4]; nibble's two rev tables).
    ("fe-static-const-by-name", F,
     "        if d[\"id\"] in self.prog.globals:\n            _, t, gname, _ = self.prog.globals[d[\"id\"]]",
     "        if d[\"id\"] in self.prog.globals:\n"
     "            _, t, gname, _ = next(g for g in self.prog.globals.values() if g[0] == d.get(\"name\"))"),
    # The dimensions of a multidimensional array taken in the wrong order
    # (`T[a][b]` as b arrays of a: `handwritten/multidim_tables.c`
    # month_days, get differ or are rejected).
    ("fe-multidim-order", F,
     '        for d in reversed(re.findall(r"\\[(\\d+)\\]", m.group(3))):',
     '        for d in re.findall(r"\\[(\\d+)\\]", m.group(3)):'),
    # Plain char unsigned (the other implementation-defined choice; the pin
    # is -fsigned-char): `handwritten/plain_char.c` sign [3], wrap, to_char
    # [200], from_char [-128] differ.
    ("fe-char-unsigned", F,
     'INT_KINDS = {"char": "i8",',
     'INT_KINDS = {"char": "u8",'),
    # An inner compound assignment's object not checked against the rest of
    # its statement (`reject/compound_sub_element.c`, `compound_sub_field.c`
    # translated).
    ("fe-compound-sub-no-root", F,
     "        self.out_roots.append((place_root(kid(n, 0)), id(n)))\n",
     ""),
    # An inner compound assignment's value is the old value of its object
    # (`handwritten/compound_subexpr.c` shift_into, init_value differ).
    ("fe-compound-sub-old-value", F,
     '        p = place(self, kid(n, 0))[0]\n        self.hoisted.append(f"(.decl {tmp} {code})")',
     '        p = place(self, kid(n, 0))[0]\n        self.hoisted.append(f"(.decl {tmp} {place(self, kid(n, 0))[1]})")'),
    # An inner compound assignment's value not wrapped to its bit-field
    # (`compound_subexpr.c` bitfield_value differs).
    ("fe-compound-sub-no-bitfield-wrap", F,
     "    return bitfield_store(place_bitfield(ctx, kid(n, 0)), code), t, e",
     "    return code, t, e"),
    # intmax_t dropped from the admitted typedef names
    # (`handwritten/std_integer_typedefs.c` rejected unexpectedly; a wrong
    # type in the table is caught by the check against the headers).
    ("fe-intmax-int", F,
     '"intmax_t": "long", "uintmax_t": "unsigned long"}',
     '"uintmax_t": "unsigned long"}'),
    # A null argument of a guard without an initialized fallback admitted
    # without the write-before-read check (`reject/nullable_read_first.c`,
    # `nullable_some_path.c` translated).
    ("fe-nullable-no-write-check", F,
     "                if prog.guards[(g.name, i)] is None and not pointee_written(prog, g, i):",
     "                if False:"),
    # A null argument copies in zero, not the fallback's initializer
    # (`handwritten/nullable_out_params.c` count differs).
    ("fe-nullable-init-ignored", F,
     '                args.append(Ex(f"(.lit {init or zero_val(t, self.prog.structs)})", t))',
     '                args.append(Ex(f"(.lit {zero_val(t, self.prog.structs)})", t))'),
    # pointee_written: a `return` path without the write accepted
    # (`reject/nullable_some_path.c` translated).
    ("fe-written-return-ignored", F,
     "    def at_exit(a):\n        if pid not in a:\n            raise NotWritten",
     "    def at_exit(a):\n        pass"),
    # pointee_written: passing `p` on counts as a write whatever the callee
    # does (`reject/nullable_pass_on_reads.c` translated).
    ("fe-written-pass-on-any", F,
     "                                y.get(\"referencedDecl\", {}).get(\"id\") == pid and pointee_written(prog, h, k):",
     "                                y.get(\"referencedDecl\", {}).get(\"id\") == pid:"),
    # An `&x` argument of an unassigned local admitted whatever the callee
    # does (`reject/uninit_out_read_first.c`, `uninit_out_some_path.c`
    # translated).
    ("fe-uninit-out-any-callee", F,
     "                    if d in tracked and pointee_written(prog, g, k):\n                        out[id(r)] = d",
     "                    if d in tracked:\n                        out[id(r)] = d"),
    # The call's write not counted as an assignment of the local
    # (`handwritten/uninit_out_args.c` rejected unexpectedly).
    ("fe-uninit-out-not-assigned", F,
     "        return a | done",
     "        return a"),
    # The unassigned local copied in as itself, not as a zero: the core's
    # read of a `declUninit` local is ub (`handwritten/uninit_out_args.c`
    # days, digits, f give EXC ub against the oracle's values).
    ("fe-uninit-out-copy-in-read", F,
     "        if id(strip_paren(kid(x, 0))) in WRITTEN_ARGS:",
     "        if False:"),
    # A test-and-write guard `if (p) *p = e;` translated without its null
    # check: with NULL the write lands on the fallback's object
    # (`handwritten/test_and_write_out_params.c` bumps differs).
    ("fe-tw-no-null-check", F,
     "            return f\"(.ite (.var {self.ctx.slots['present:' + TW_GUARDS[id(n)]]}) {t} {e})\"",
     "            return t"),
    # pointee_written for a null argument counts the test-and-write
    # guards as taken (`reject/tw_null_only_guarded_write.c` translated).
    ("fe-tw-null-guards-taken", F,
     "    taken = {gid: present for gid, q in TW_GUARDS.items() if q == pid}",
     "    taken = {gid: True for gid, q in TW_GUARDS.items() if q == pid}"),
    # A return before the fallback guard required to have written *p with a
    # null argument (`handwritten/test_and_write_out_params.c` secs rejected
    # unexpectedly).
    ("fe-tw-fallback-from-start", F,
     "        if \"$fb\" in a:\n            at_exit(a)",
     "        at_exit(a)"),
    # goto: a jump to a label resumes at the block's start instead of the
    # label's segment (`goto.c` skip [1,1], chain, sum_to).
    ("fe-goto-segment-start", F,
     'f"{lit_int(si)}), (.assign (.var {gj}) {lit_int(-1)})]) {dispatch})")',
     'f"{lit_int(0)}), (.assign (.var {gj}) {lit_int(-1)})]) {dispatch})")'),
    # goto: a pending jump is not carried out of an inner loop, which then
    # just ends (`goto.c` find_pair, outer_label, digits).
    ("fe-goto-not-carried", F,
     "        if not self.targets or self.gj is None:\n            return []",
     "        if True:\n            return []"),
    # A break inside a block holding labels leaves only that block, not the
    # loop (`goto.c` scan [20], retry [10]).
    ("fe-goto-break-local", F,
     '        if self.targets and self.targets[-1] == "goto":\n            return f"(.block [(.assign (.var {self.pending()}) {lit_int(PENDING_BREAK)}), .brk])"',
     '        if False:\n            return ""'),
    # The definite assignment analysis ignores goto states: a label is
    # reached only by falling in (`reject/goto_uninit_path.c`).
    ("fe-uninit-goto-ignored", F,
     "            label_now[t] = a if t not in label_now else meet([label_now[t], a])\n",
     "            pass\n"),
    # One pass of the analysis, no fixpoint: the optimistic first pass
    # admits a read a backward goto makes uninitialised
    # (`reject/goto_uninit_backward.c`, `goto_uninit_backward2.c`).
    ("fe-uninit-goto-one-pass", F,
     "        if label_now == label_in:\n            break",
     "        if True:\n            break"),
    # A forward jump past a declaration admitted (`reject/goto_past_init.c`).
    ("fe-goto-past-decl", F,
     "        for c in blk.get(\"inner\", [])[gi + 1:li]:",
     "        for c in []:"),
    # A struct tag spelled like an anonymous struct's typedef name admitted
    # (`reject/typedef_anon_struct_tag_clash.c`,
    # `typedef_anon_struct_tag_before.c`: one spelling `struct pt` for two types).
    ("fe-anon-struct-tag-clash", F,
     "            if name in STRUCT_TAGS:\n                reject(",
     "            if False:\n                reject("),
    # Block-scope anonymous unions not registered: their variables are
    # rejected as anonymous unions (`union_block_anon.c` rejected).
    ("fe-block-union-unmapped", F,
     '                                if ANON_UNION_SPELLING.setdefault(m.group(), f"union {key}") != f"union {key}":',
     '                                if False:'),
    # A union struct member read whole with the fields at packed offsets
    # (padding ignored: `union_struct_whole.c` mixed, ext_roundtrip,
    # inner_padding).
    ("fe-union-struct-packed", F,
     "        if off % b:\n            pads.append((off, b - off % b))\n            off += b - off % b\n",
     ""),
    # A whole struct member stored without the fields after the first
    # (`union_struct_whole.c` f64_join, init_from_value).
    ("fe-union-whole-store-first", F,
     "    for i, (k, off) in enumerate(mem[1].values()):\n        code = (f'(.lib \"c::uset\"",
     "    for i, (k, off) in list(enumerate(mem[1].values()))[:1]:\n        code = (f'(.lib \"c::uset\""),
    # Field names checked against every name the headers declare, as a
    # file-scope name is (`field_library_names.c` rejected: `exp`, `abs`).
    ("fe-field-library-names", F,
     "    if name in _FIELD_MACROS:\n        reject(",
     "    if name in _FIELD_MACROS or name in library_names():\n        reject("),
    # Field names not checked against the headers' macros
    # (`reject/libc_macro_field.c`, `libc_macro_field_stdout.c`).
    ("fe-field-macros-unchecked", F,
     "    if name in _FIELD_MACROS:\n        reject(",
     "    if False:\n        reject("),
    # The headers' aliases of admitted typedef names not admitted: a common
    # type spelled `__int32_t` is rejected (`stdint_least_fast.c`
    # least32_mul, fast16 sums).
    ("fe-std-typedef-alias-chain", F,
     "            if cur not in decls or cur in TYPEDEFS:\n                break",
     "            if True:\n                break"),
    # `&T[i]` of a static const table admitted for any callee, even one
    # that may not read the element first (`reject/table_element_late_read.c`,
    # `table_element_call_first.c`).
    ("fe-table-arg-any-callee", F,
     "                if not reads_first(g, i):\n                    reject(",
     "                if False:\n                    reject("),
    # Every argument naming an out-argument's object admitted, not only the
    # call's own by-value ones (`reject/out_byval_nested_call.c`,
    # `out_byval_other_call.c`: a read beside the call; `out_twice.c`).
    ("fe-out-byval-any", F,
     "            self.out_roots.append((root, {id(a)} | {id(b) for b in byval} | set((same or {}).get(j, []))))",
     "            self.out_roots.append((root, {id(n)}))"),
    # By-value arguments naming the out-argument's object rejected as before
    # (`out_arg_by_value.c` rejected).
    ("fe-out-byval-none", F,
     "            self.out_roots.append((root, {id(a)} | {id(b) for b in byval} | set((same or {}).get(j, []))))",
     "            self.out_roots.append((root, {id(a)} | set((same or {}).get(j, []))))"),
    # `register` pointer parameters rejected as before
    # (`register_pointer_params.c` rejected).
    ("fe-register-pointer-param", F,
     "    if param and \"*\" in qt and \"[\" not in qt:\n        return\n",
     "    if False:\n        return\n"),
    # An assignment in a && right operand run even when the left operand
    # is false (`assign_in_logical.c` guarded_mul [2147483647,0]: ub).
    ("fe-logical-rhs-unconditional", F,
     "        self.hoisted.append(f\"(.ite (.var {tmp}) {run_b} .skip)\" if op == \"&&\"",
     "        self.hoisted.append(f\"(.ite (.lit (.bool true)) {run_b} .skip)\" if op == \"&&\""),
    # || run like && (`assign_in_logical.c` first_set, lazy_abort).
    ("fe-logical-or-as-and", F,
     "                            else f\"(.ite (.var {tmp}) .skip {run_b})\")",
     "                            else f\"(.ite (.var {tmp}) {run_b} .skip)\")"),
    # A && right operand's assignments counted as definite after it
    # (`reject/cond_assign_and_right_not_definite.c` accepted).
    ("fe-logical-rhs-definite", F,
     "                    reads({\"kind\": \"ParenExpr\", \"inner\": [kid(x, 1)]}, a1)\n                    inner_assigned |= a1 - a",
     "                    inner_assigned |= reads({\"kind\": \"ParenExpr\", \"inner\": [kid(x, 1)]}, a1) - a"),
    # Calls with out-parameters admitted in a && right operand
    # (`reject/cond_assign_and_out_call.c` accepted).
    ("fe-logical-rhs-out-call", F,
     "        if not self.hoist_ok or self.loop_cond or self.cond_rhs:\n            reject(f\"a call with {what}",
     "        if not self.hoist_ok or self.loop_cond:\n            reject(f\"a call with {what}"),
    # A test-and-write guard's else branch dropped (`test_and_write_else.c`
    # divr_both, norm_*: the null path's work lost).
    ("fe-tw-else-dropped", F,
     "            e = self.stmt(inner[o]) if o is not None else \".skip\"",
     "            e = \".skip\""),
    # The reversed guard's branches swapped (`norm_days`: the write runs
    # when absent, the fallback when present).
    ("fe-tw-reversed-not-swapped", F,
     "                w, o = (2, 1) if neg else (1, 2 if x.get(\"hasElse\") else None)",
     "                w, o = (1, 2) if neg else (1, 2 if x.get(\"hasElse\") else None)"),
    # An else branch naming the parameter admitted
    # (`reject/tw_else_uses_param.c` accepted).
    ("fe-tw-else-unchecked", F,
     "                if o is not None and mentions(x[\"inner\"][o], pid):",
     "                if False:"),
    # `p + k` in a comparison or an end pointer's initializer read as `p`
    # (`pointer_end.c` sum8, dec: the end at the start).
    ("fe-ptr-offset-no-delta", F,
     "        return merge(ptr_off(f\"(.field (.var {s}) 0)\", f\"(.bin .add (.field (.var {s}) 1) {delta})\"),\n                     int_type(\"i128\"), [k], risky=True)",
     "        return merge(f\"(.field (.var {s}) 1)\", int_type(\"i128\"), [k], risky=True)"),
    # A pointer difference with its operands swapped (`pointer_end.c` sum8
    # left, first_zero).
    ("fe-ptr-diff-swapped", F,
     "        return merge(f\"(.conv .i64 (.bin .sub {a.code} {b.code}))\", t, [a, b])",
     "        return merge(f\"(.conv .i64 (.bin .sub {b.code} {a.code}))\", t, [a, b])"),
    # Pointers into different arrays compared as offsets
    # (`reject/walk_end_other_array.c`, `walk_end_two_params.c` accepted).
    ("fe-ptr-cmp-other-array", F,
     "        if forms[0][1] != forms[1][1]:\n            reject(f\"comparison or difference of pointers",
     "        if False:\n            reject(f\"comparison or difference of pointers"),
    # `p - k` as `p + k` (`pointer_end.c` back_k).
    ("fe-ptr-minus-as-plus", F,
     "        return (\"p\", q[1], k, q[3], -1 if n[\"opcode\"] == \"-\" else 1)",
     "        return (\"p\", q[1], k, q[3], 1)"),
    # `end = p + n;` of an end pointer declared without an initializer
    # stores offset 0, the start of the array (`pointer_end_assigned.c` runs,
    # backs, ea).
    ("fe-end-assign-start", F,
     "            return f\"(.assign (.var {self.ctx.slots[d]}) {self.ctx.ptr_offset(kid(n, 1)).code})\"",
     "            return f\"(.assign (.var {self.ctx.slots[d]}) {lit_int(0, 'i128')})\""),
    # A second assignment of such an end pointer admitted
    # (`reject/walk_end_assigned_twice.c` accepted).
    ("fe-end-assign-twice", F,
     "            if len(forms) > 1:\n                reject(f\"end pointer {name} assigned more than once",
     "            if False:\n                reject(f\"end pointer {name} assigned more than once"),
    # A label before the assignment admitted (`reject/walk_end_assigned_after_use.c`
    # accepted: the goto path reads `end` before the first assignment).
    ("fe-end-assign-after-label", F,
     "            if any(c.get(\"kind\") == \"LabelStmt\" for c in top[:at]):",
     "            if False:"),
    # `return NULL;` reported as non-null (`return_out_param_or_null.c`
    # hour_of [-1], sum3 [-1,2,3]).
    ("fe-ret-null-as-present", F,
     "                return out_return(self.ctx, \"(.lit (.bool false))\") if self.ctx.fn.ret_null else \\",
     "                return out_return(self.ctx, \"(.lit (.bool true))\") if self.ctx.fn.ret_null else \\"),
    # A forwarded callee's presence bit dropped: `return g(...)` always
    # non-null (`capped [-5,200]`).
    ("fe-ret-null-forward-present", F,
     "            if e.rep == (\"bool\",):\n                return out_return(self.ctx, e.code)",
     "            if e.rep == (\"bool\",):\n                return f\"(.block [(.eval {e.code}), {out_return(self.ctx, flag)}])\""),
    # `== NULL` read as `!= NULL` (`hour_of`, `tests`).
    ("fe-ret-null-eq-as-ne", F,
     "            return merge(f\"(.lnot {e.code})\" if op == \"==\" else e.code, (\"pbool\",), [e])",
     "            return merge(e.code, (\"pbool\",), [e])"),
    # Any use of a result that may be null admitted as a null test
    # (`reject/ret_null_arrow.c`, `ret_null_stored.c` ...: an internal error,
    # not the rejection).
    ("fe-ret-null-any-use", F,
     "            elif k == \"UnaryOperator\" and par.get(\"opcode\") == \"!\":\n                ok = True",
     "            elif True:\n                ok = True"),
    # A row pointer starting at offset 0 for `&t[i][k]` (`table_pointer.c`
    # days_from [1,1,2]).
    ("fe-table-ptr-offset-zero", F,
     "                        off = ptr_off(arr.code, f\"(.conv .i128 {ctx.walk_index(k, e)})\")",
     "                        off = lit_int(0, \"i128\")"),
    # The row index ignored: every row pointer into row 0 (`table_pointer.c`
    # month_day [2024,59], month_len [1,1]).
    ("fe-table-ptr-first-row", F,
     "                        arr = ctx.expr(kid(init, 0))\n                        off = lit_int(0, \"i128\")",
     "                        arr = ctx.expr(kid(init, 0))\n                        arr.code = re.sub(r\"^\\(\\.index \\(\\.lit (gv\\d+)\\) .*\\)$\", r\"(.index (.lit \\1) (.lit (.int .i32 0)))\", arr.code)\n                        off = lit_int(0, \"i128\")"),
    # Pointers into mutable global arrays admitted as tables
    # (`reject/table_ptr_mutable_global.c` accepted: a global may be
    # changed by name while the pointer holds a copy).
    ("fe-table-ptr-mutable-global", F,
     "    if x.get(\"kind\") != \"DeclRefExpr\" or x.get(\"referencedDecl\", {}).get(\"id\") not in prog.globals:\n        return None\n    where = f\"table row",
     "    if x.get(\"kind\") != \"DeclRefExpr\" or x.get(\"referencedDecl\", {}).get(\"id\") not in {**prog.globals, **prog.mglobals}:\n        return None\n    where = f\"table row"),
    # errno at a case's entry not zero (`errno_state.c` initial [5]).
    ("fe-errno-initial-nonzero", F,
     "    prog.mglobals[ERRNO_ID] = (\"errno\", (\"int\",), f\"gm{len(prog.mglobals)}\", \"(.int .i32 0)\")",
     "    prog.mglobals[ERRNO_ID] = (\"errno\", (\"int\",), f\"gm{len(prog.mglobals)}\", \"(.int .i32 1)\")"),
    # errno a local of each function: a callee's write not seen by its
    # caller (`errno_state.c` convert, chained).
    ("fe-errno-not-copied-out", F,
     "        f.gw = [g for g in order if g in writes[name]]",
     "        f.gw = [g for g in order if g in writes[name] and g != ERRNO_ID]"),
]
