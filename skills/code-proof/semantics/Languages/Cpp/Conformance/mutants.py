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

"""Mutants of the Cpp slice for `tools/langmutate.py`: each is a deliberate bug
in the core interpreter rules Cpp relies on, the Cpp library/runner, or the
frontend (`cpp2lhl.py`), as (id, file relative to the repository, old text, new
text); `old` must occur exactly once in the file."""

INT = "Core/Int.lean"
INTERP = "Core/Interp.lean"
STD = "Languages/Cpp/Lib/Std.lean"
RUN = "Languages/Cpp/Semantics/Run.lean"
F = "Languages/Cpp/Frontend/cpp2lhl.py"

# (id, file, old, new)
MUTANTS = [
    # --- Core/Int.lean: C++20 two's-complement integer rules -----------------
    # Signed overflow wraps instead of UB (`ints.cpp` add/sub/mul, `fixed_ints.cpp` add_i64).
    ("core-checked-signed-wraps", INT,
     "def checked (k : IntKind) (z : Int) : Option Int :=\n"
     "  if k.signed then (if k.inRange z then some z else none) else some (k.wrap z)",
     "def checked (k : IntKind) (z : Int) : Option Int :=\n"
     "  some (k.wrap z)"),
    # Division by zero returns 0 instead of UB (`ints.cpp` quot [1,0]).
    ("core-div-by-zero-defined", INT,
     "  | .div, a, b =>\n"
     "      if b = 0 then none",
     "  | .div, a, b =>\n"
     "      if b = 0 then some 0"),
    # INT_MIN / -1 does not trap (`ints.cpp` quot [-2147483648,-1]).
    ("core-div-min-neg1-defined", INT,
     "      else if k.signed && a = k.min && b = -1 then none\n"
     "      else checked k (a.tdiv b)",
     "      else some (k.wrap (a.tdiv b))"),
    # Division floors instead of truncating toward zero (`ints.cpp` quot [-7,2]).
    ("core-div-floor", INT,
     "      else checked k (a.tdiv b)",
     "      else checked k (a / b)"),
    # Remainder by zero returns 0 instead of UB (`ints.cpp` rem [5,0]).
    ("core-rem-by-zero-defined", INT,
     "  | .rem, a, b =>\n"
     "      if b = 0 then none",
     "  | .rem, a, b =>\n"
     "      if b = 0 then some 0"),
    # INT_MIN % -1 does not trap (`ints.cpp` rem [-2147483648,-1]).
    ("core-rem-min-neg1-defined", INT,
     "      else if k.signed && a = k.min && b = -1 then none\n"
     "      else checked k (a.tmod b)",
     "      else checked k (a.tmod b)"),
    # Remainder uses Euclidean/floor mod instead of truncating (`ints.cpp` rem [-7,2]).
    ("core-rem-floor", INT,
     "      else checked k (a.tmod b)",
     "      else checked k (a % b)"),
    # Left shift allows count == width (`ints.cpp` shl [1,32]).
    ("core-shl-count-width", INT,
     "  | .shl, a, b =>\n"
     "      if b < 0 || b ≥ k.width then none",
     "  | .shl, a, b =>\n"
     "      if b < 0 || b > k.width then none"),
    # Left shift allows negative count (`ints.cpp` shl [1,-1]).
    ("core-shl-negative-count", INT,
     "  | .shl, a, b =>\n"
     "      if b < 0 || b ≥ k.width then none",
     "  | .shl, a, b =>\n"
     "      if b ≥ k.width then none"),
    # Left shift rejects signed wrap instead of C++20 modulo-2^N (`ints.cpp` shl [1,31], [-1,4]).
    ("core-shl-no-wrap", INT,
     "      else some (k.wrap (a * 2 ^ b.toNat))",
     "      else checked k (a * 2 ^ b.toNat)"),
    # Right shift allows count == width (`ints.cpp` shr [1,32]).
    ("core-shr-count-width", INT,
     "  | .shr, a, b =>\n"
     "      if b < 0 || b ≥ k.width then none",
     "  | .shr, a, b =>\n"
     "      if b < 0 || b > k.width then none"),
    # Right shift of negative value truncates instead of arithmetic shift (`ints.cpp` shr [-1,31]).
    ("core-shr-trunc", INT,
     "      else some (a / 2 ^ b.toNat)   -- floor division: arithmetic shift for negative `a`",
     "      else some (a.tdiv (2 ^ b.toNat))"),
    # Unary negation wraps instead of UB on MIN (`ints.cpp` neg [-2147483648]).
    ("core-negate-wraps", INT,
     "def negate (k : IntKind) (a : Int) : Option Int := checked k (-a)",
     "def negate (k : IntKind) (a : Int) : Option Int := some (k.wrap (-a))"),
    # Signed conversion wraps as unsigned (`casts.cpp` u32_to_i32 [4294967295]).
    ("core-wrap-signed-as-unsigned", INT,
     "  if k.signed && r > k.max then r - m else r",
     "  r"),
    # Bitwise NOT off by one (`ints.cpp` bits).
    ("core-bnot-wrong", INT,
     "def complement (k : IntKind) (a : Int) : Int := k.wrap (-a - 1)",
     "def complement (k : IntKind) (a : Int) : Int := k.wrap (-a)"),

    # --- Core/Interp.lean: control flow, arrays, calls ---------------------
    # Array read out of bounds returns 0 instead of UB (`arrays.cpp` local_arr [4], [-1]).
    ("core-elemof-no-bounds", INTERP,
     "      if h : 0 ≤ z ∧ z.toNat < vs.length then pure vs[z.toNat]\n"
     "      else throw (.ub \"vector index out of range\")",
     "      if h : 0 ≤ z ∧ z.toNat < vs.length then pure vs[z.toNat]\n"
     "      else pure (.int .i32 0)"),
    # Array write out of bounds silently ignored instead of UB (`array_writes.cpp` write_elem [4,99], [-1,99]).
    ("core-setelem-no-bounds", INTERP,
     "      if 0 ≤ z ∧ z.toNat < vs.length then pure (.seq t (vs.set z.toNat e))\n"
     "      else throw (.ub \"vector index out of range\")",
     "      if 0 ≤ z ∧ z.toNat < vs.length then pure (.seq t (vs.set z.toNat e))\n"
     "      else pure (.seq t vs)"),
    # && evaluates RHS even when LHS is false (`bools.cpp` safe_div_gt [10,0,4]).
    ("core-land-no-shortcircuit", INTERP,
     "  | n + 1, .land e₁ e₂ => do\n"
     "      if ← asBool (← eval P L n e₁) then pure (.bool (← asBool (← eval P L n e₂)))\n"
     "      else pure (.bool false)",
     "  | n + 1, .land e₁ e₂ => do\n"
     "      let b₁ ← asBool (← eval P L n e₁)\n"
     "      let b₂ ← asBool (← eval P L n e₂)\n"
     "      pure (.bool (b₁ && b₂))"),
    # || evaluates RHS even when LHS is true (`bools.cpp` safe_or [10,0]).
    ("core-lor-no-shortcircuit", INTERP,
     "  | n + 1, .lor e₁ e₂ => do\n"
     "      if ← asBool (← eval P L n e₁) then pure (.bool true)\n"
     "      else pure (.bool (← asBool (← eval P L n e₂)))",
     "  | n + 1, .lor e₁ e₂ => do\n"
     "      let b₁ ← asBool (← eval P L n e₁)\n"
     "      let b₂ ← asBool (← eval P L n e₂)\n"
     "      pure (.bool (b₁ || b₂))"),
    # if/else branches swapped (`control.cpp`, `structs.cpp`).
    ("core-ite-flipped", INTERP,
     "  | n + 1, .ite c t e => do\n"
     "      if ← asBool (← eval P L n c) then exec P L n t else exec P L n e",
     "  | n + 1, .ite c t e => do\n"
     "      if ← asBool (← eval P L n c) then exec P L n e else exec P L n t"),
    # do-while checks condition before first iteration (`control.cpp` do_count [0]).
    ("core-dowhile-skip-first", INTERP,
     "  | n + 1, .doWhile body c => do\n"
     "      let r ← tryCatch (do exec P L n body; pure true) fun\n"
     "        | .brk => pure false\n"
     "        | .cont => pure true\n"
     "        | a => throw a\n"
     "      if r then\n"
     "        if ← asBool (← eval P L n c) then exec P L n (.doWhile body c)",
     "  | n + 1, .doWhile body c => do\n"
     "      if ← asBool (← eval P L n c) then\n"
     "        let r ← tryCatch (do exec P L n body; pure true) fun\n"
     "          | .brk => pure false\n"
     "          | .cont => pure true\n"
     "          | a => throw a\n"
     "        if r then exec P L n (.doWhile body c)"),
    # continue in a for/while loop skips the step (`control.cpp` sum_odd [6]).
    ("core-loop-continue-skips-step", INTERP,
     "        let r ← tryCatch (do exec P L n body; pure true) fun\n"
     "          | .brk => pure false\n"
     "          | .cont => pure true\n"
     "          | a => throw a\n"
     "        if r then\n"
     "          exec P L n step\n"
     "          exec P L n (.loop c body step)",
     "        let r ← tryCatch (do exec P L n body; pure (true, true)) fun\n"
     "          | .brk => pure (false, false)\n"
     "          | .cont => pure (true, false)\n"
     "          | a => throw a\n"
     "        if r.1 then\n"
     "          if r.2 then exec P L n step\n"
     "          exec P L n (.loop c body step)"),
    # Function call fails to restore caller's locals (`bounds.cpp` step3, `algorithms.cpp`).
    ("core-call-no-restore-locals", INTERP,
     "          modify fun s => { s with locals := saved, uninit := savedUninit }\n"
     "          pure r",
     "          pure r"),

    # --- Languages/Cpp/Lib/Std.lean & Semantics/Run.lean -------------------
    # std::abort() returns unit instead of faulting (`control.cpp` maybe_abort [true]).
    ("lib-abort-returns-unit", STD,
     "  | \"cpp::abort\", [] => throw (.fault \"abort\")",
     "  | \"cpp::abort\", [] => pure .unit"),
    # Case arguments of any integer kind range-checked as i32 (`fixed_ints.cpp` wrap_u32 [4294967295,1]).
    ("runner-int-as-i32", RUN,
     "  | _ + 1, .int k, .int z => if k.inRange z then some (.int k z) else none",
     "  | _ + 1, .int k, .int z => if IntKind.i32.inRange z then some (.int .i32 z) else none"),
    # Short array case arguments not zero-padded (`arrays.cpp` sum_buf [[[5,6],4]]).
    ("runner-array-no-zero-pad", RUN,
     "        pure (.seq t.core (vs ++ List.replicate (k - xs.length) z))",
     "        pure (.seq t.core vs)"),

    # --- Frontend: integer promotion and conversion ------------------------
    # IntegralCast dropped (`casts.cpp` neg_to_u32 [-1], narrow_i8 [255]).
    ("fe-integral-cast-dropped", F,
     "                out = merge(f\"(.conv .{to[1]} {e.code})\", to, [e])",
     "                out = merge(e.code, to, [e])"),
    # IntegralToBoolean dropped (`bools.cpp` int_to_bool [-42]).
    ("fe-int-to-bool-dropped", F,
     "            return merge(f\"(.toBool {e.code})\", (\"bool\",), [e])",
     "            return merge(e.code, (\"bool\",), [e])"),
    # Compound assignment on narrow int omits conversion back (`fixed_ints.cpp` add_i8 [100,50]).
    ("fe-compound-no-convert-back", F,
     "        if comp_t != t:\n"
     "            res = f\"(.conv .{t[1]} {res})\"",
     "        if False:\n"
     "            res = f\"(.conv .{t[1]} {res})\""),
    # Compound assignment on narrow int omits LHS promotion (`fixed_ints.cpp` add_i8 [100,50]).
    ("fe-compound-no-promote-lhs", F,
     "        lhs_val = r if comp_t == t else f\"(.conv .{comp_t[1]} {r})\"",
     "        lhs_val = r"),
    # ++/-- on narrow int omits integer promotion (`fixed_ints.cpp` inc_i16 [32767]).
    ("fe-incr-no-promotion", F,
     "        if KIND_BITS[k] < 32:\n"
     "            res = f\"(.conv .{k} (.bin .{bop} (.conv .i32 {r}) (.lit (.int .i32 1))))\"",
     "        if False:\n"
     "            res = f\"(.conv .{k} (.bin .{bop} (.conv .i32 {r}) (.lit (.int .i32 1))))\""),

    # --- Frontend: reference and alias handling ----------------------------
    # Local lvalue reference copies by value instead of aliasing (`refs_local.cpp`).
    ("fe-ref-local-copy", F,
     "                self.ctx.ref_aliases[d[\"id\"]] = (p, r, t, root)\n"
     "                out.append(\".skip\")",
     "                slot = self.ctx.new_slot(d[\"id\"], t)\n"
     "                out.append(f\"(.decl {slot} {r})\")"),
    # Local reference to dynamically indexed element admitted (`reject/ref_dynamic_index.cpp`).
    ("fe-ref-local-dynamic-index-allowed", F,
     "            if i.const is None:\n"
     "                reject(f\"local reference to dynamically indexed array element ({line_of(n)})\")",
     "            if False:\n"
     "                reject(f\"local reference to dynamically indexed array element ({line_of(n)})\")"),
    # Local reference to out-of-bounds array element admitted (`reject/ref_oob_index.cpp`).
    ("fe-ref-local-oob-index-allowed", F,
     "            if not safe:\n"
     "                reject(f\"local reference to out-of-bounds array element ({line_of(n)})\")",
     "            if False:\n"
     "                reject(f\"local reference to out-of-bounds array element ({line_of(n)})\")"),
    # Copy-out of non-const reference parameters dropped (`refs_param.cpp`, `algorithms.cpp`).
    ("fe-ref-param-no-copy-out", F,
     "        for idx, (p, _, _) in enumerate(mut_places, start=1):\n"
     "            stmts.append(f\"(.assign {p} (.field (.var {tmp}) {idx}))\")",
     "        pass"),
    # Aliased non-const reference arguments admitted (`reject/ref_alias_mut.cpp`).
    ("fe-ref-param-alias-mut-unchecked", F,
     "                if root in mut_roots:\n"
     "                    reject(f\"aliased reference arguments in call to {callee_fn.qname} ({line_of(call_node)})\")",
     "                if False:\n"
     "                    reject(f\"aliased reference arguments in call to {callee_fn.qname} ({line_of(call_node)})\")"),
    # Aliased const and non-const reference arguments admitted (`reject/ref_alias_const.cpp`).
    ("fe-ref-param-alias-const-unchecked", F,
     "        for cr in cref_roots:\n"
     "            if cr in mut_roots:\n"
     "                reject(f\"aliased const and non-const reference arguments in call to {callee_fn.qname} ({line_of(call_node)})\")",
     "        pass"),
    # Aliased reference argument and index admitted (`reject/ref_alias_index.cpp`).
    ("fe-ref-param-alias-index-unchecked", F,
     "        for _, _, islots in mut_places:\n"
     "            if islots & mut_roots:\n"
     "                reject(f\"aliased reference argument and index in call to {callee_fn.qname} ({line_of(call_node)})\")",
     "        pass"),
    # Assignment target aliasing reference argument admitted (`reject/ref_alias_dest.cpp`).
    ("fe-ref-param-alias-dest-unchecked", F,
     "            if dp_root in mut_roots or (dp_islots & mut_roots):\n"
     "                reject(f\"assignment target aliases reference argument in call to {callee_fn.qname} ({line_of(call_node)})\")",
     "            if False:\n"
     "                reject(f\"assignment target aliases reference argument in call to {callee_fn.qname} ({line_of(call_node)})\")"),
    # Call with non-const reference param admitted inside expression (`reject/ref_call_in_expr.cpp`).
    ("fe-ref-call-in-expr-allowed", F,
     "        if callee_fn.has_mut_refs:\n"
     "            reject(f\"call to {callee_fn.qname} with non-const reference parameter inside an expression ({line_of(n)})\")",
     "        if False:\n"
     "            reject(f\"call to {callee_fn.qname} with non-const reference parameter inside an expression ({line_of(n)})\")"),
    # Reference return/field types admitted (`reject/ref_return.cpp`, `reject/struct_ref_field.cpp`).
    ("fe-ref-value-type-allowed", F,
     "    if qt.endswith(\"&\") or \"(&)\" in qt:\n"
     "        reject(f\"reference type {qt} outside the slice ({where})\")",
     "    if False:\n"
     "        reject(f\"reference type {qt} outside the slice ({where})\")"),
    # Rvalue reference parameters/locals admitted (`reject/rvalue_ref.cpp`).
    ("fe-rvalue-ref-allowed", F,
     "    qt = raw_type_str(tdict).strip()\n"
     "    if qt.endswith(\"&&\"):\n"
     "        reject(f\"rvalue reference type {qt} ({where})\")",
     "    qt = raw_type_str(tdict).strip()\n"
     "    if False:\n"
     "        reject(f\"rvalue reference type {qt} ({where})\")"),

    # --- Frontend: overload resolution and namespaces ----------------------
    # Overloads not mangled by parameter types (`overloads.cpp` rejected as duplicate).
    ("fe-overload-no-mangle", F,
     "        if len(by_qname[fn.qname + fn.targs]) == 1:\n"
     "            fn.key = fn.qname + fn.targs\n"
     "        else:\n"
     "            ptys = \",\".join(type_mangle(m, t) for _, _, m, t in fn.params)\n"
     "            fn.key = f\"{fn.qname}{fn.targs}({ptys})\"",
     "        fn.key = fn.qname + fn.targs"),
    # Forward-declared overloads not linked to definitions (`overloads.cpp` rejected).
    ("fe-overload-no-prevdecl-link", F,
     "        cur = prev_map.get(def_id)\n"
     "        while cur:\n"
     "            prog.decl_to_def[cur] = def_id\n"
     "            cur = prev_map.get(cur)",
     "        pass"),
    # Namespace qualification dropped (`namespaces.cpp` collides/fails).
    ("fe-namespace-unqualified", F,
     "            collect_scope(prog, n.get(\"inner\", []), ns + (name,), declared, prev_map)",
     "            collect_scope(prog, n.get(\"inner\", []), ns, declared, prev_map)"),
    # Anonymous namespace admitted (`reject/namespace_anon.cpp`).
    ("fe-namespace-anon-allowed", F,
     "            if not name:\n"
     "                reject(f\"anonymous namespace ({line_of(n)})\")\n"
     "            check_name(name, \"namespace\")\n"
     "            collect_scope(prog, n.get(\"inner\", []), ns + (name,), declared, prev_map)",
     "            if name:\n"
     "                check_name(name, \"namespace\")\n"
     "            collect_scope(prog, n.get(\"inner\", []), ns + ((name,) if name else ()), declared, prev_map)"),
    # Inline namespace admitted (`reject/namespace_inline.cpp`).
    ("fe-namespace-inline-allowed", F,
     "            if n.get(\"isInline\"):\n"
     "                reject(f\"inline namespace ({line_of(n)})\")",
     "            if False:\n"
     "                reject(f\"inline namespace ({line_of(n)})\")"),

    # --- Frontend: aggregate structs and struct copy -----------------------
    # Implicit trivial struct copy assignment rejected (`structs.cpp` make_point).
    ("fe-struct-copy-assign-rejected", F,
     "        if ref.get(\"id\") not in self.ctx.prog.implicit_assign_ids:\n"
     "            reject(f\"user-defined operator {ref.get('name', '')} ({line_of(n)})\")",
     "        if True:\n"
     "            reject(f\"user-defined operator {ref.get('name', '')} ({line_of(n)})\")"),
    # Implicit trivial struct copy construction rejected (`structs.cpp` make_point).
    ("fe-struct-copy-ctor-rejected", F,
     "        if t[0] != \"struct\":\n"
     "            reject(f\"constructor call for non-struct ({line_of(n)})\")",
     "        if True:\n"
     "            reject(f\"constructor call for non-struct ({line_of(n)})\")"),
    # Struct field read always selects field 0 (`structs.cpp` area, make_point).
    ("fe-struct-field-index-zero", F,
     "        return merge(f\"(.field {base.code} {i})\", self.prog.structs[base.rep[1]][i][1], [base])",
     "        return merge(f\"(.field {base.code} 0)\", self.prog.structs[base.rep[1]][i][1], [base])"),
    # `class` tag admitted as struct (`reject/class_decl.cpp`).
    ("fe-class-tag-allowed", F,
     "    if n.get(\"tagUsed\") != \"struct\":\n"
     "        reject(f\"non-struct record ({n.get('tagUsed')}, {line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"non-struct record ({n.get('tagUsed')}, {line_of(n)})\")"),
    # Struct inheritance admitted (`reject/struct_base.cpp`).
    ("fe-struct-base-allowed", F,
     "    if n.get(\"bases\"):\n"
     "        reject(f\"struct with base class ({name}, {line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"struct with base class ({name}, {line_of(n)})\")"),
    # Non-aggregate / non-trivial struct admitted (`reject/struct_ctor.cpp`, `struct_dtor.cpp`).
    ("fe-struct-non-agg-allowed", F,
     "    if not dd.get(\"isAggregate\") or not dd.get(\"isTrivial\"):\n"
     "        reject(f\"non-trivial or non-aggregate struct {name} ({line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"non-trivial or non-aggregate struct {name} ({line_of(n)})\")"),
    # Bit-field admitted (`reject/struct_bitfield.cpp`).
    ("fe-struct-bitfield-allowed", F,
     "        if f.get(\"isBitfield\"):\n"
     "            reject(f\"bit-field {f.get('name')} ({line_of(f)})\")",
     "        if False:\n"
     "            reject(f\"bit-field {f.get('name')} ({line_of(f)})\")"),
    # Empty struct admitted (`reject/struct_empty.cpp`).
    ("fe-struct-empty-allowed", F,
     "    if not fields:\n"
     "        reject(f\"empty struct {qname} ({line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"empty struct {qname} ({line_of(n)})\")"),
    # Nested struct definition admitted (`reject/struct_nested.cpp`).
    ("fe-struct-nested-allowed", F,
     "        if fk == \"CXXRecordDecl\":\n"
     "            reject(f\"nested struct definition ({line_of(f)})\")",
     "        if False:\n"
     "            reject(f\"nested struct definition ({line_of(f)})\")"),

    # --- Frontend: array indexing and size bounds --------------------------
    # Array index expression replaced with 0 (`arrays.cpp`, `bounds.cpp`).
    ("fe-array-index-zero", F,
     "        return merge(f\"(.index {a.code} {i.code})\", a.rep[1], [a, i], risky=not safe)",
     "        return merge(f\"(.index {a.code} (.lit (.int .i32 0)))\", a.rep[1], [a, i], risky=not safe)"),
    # Partial array initializer omits zero-fill of trailing elements (`arrays.cpp` local_arr, `bounds.cpp`).
    ("fe-array-partial-no-zero", F,
     "            if rest:\n"
     "                z = f\"(.lit {zero_val(t[1], self.prog.structs)})\"",
     "            if False:\n"
     "                z = f\"(.lit {zero_val(t[1], self.prog.structs)})\""),
    # Array length bound disabled (`reject/array_too_long.cpp`).
    ("fe-array-len-bound-off", F,
     "        if not 1 <= arr_len <= MAX_ARRAY_LEN:\n"
     "            reject(f\"array length {arr_len} outside 1..{MAX_ARRAY_LEN} ({where})\")",
     "        if False:\n"
     "            reject(f\"array length {arr_len} outside 1..{MAX_ARRAY_LEN} ({where})\")"),
    # Multidimensional array admitted (`reject/multidim_array.cpp`).
    ("fe-array-multidim-allowed", F,
     "    if re.search(r\"\\]\\[\", qt):\n"
     "        reject(f\"multidimensional array ({where})\")",
     "    if False:\n"
     "        reject(f\"multidimensional array ({where})\")"),
    # Object size bound disabled (`reject/struct_too_big.cpp`).
    ("fe-type-bytes-bound-off", F,
     "    if sizeof(t, structs) > MAX_TYPE_BYTES:\n"
     "        reject(f\"object size over {MAX_TYPE_BYTES} bytes ({where})\")",
     "    if False:\n"
     "        reject(f\"object size over {MAX_TYPE_BYTES} bytes ({where})\")"),

    # --- Frontend: other acceptance and rejection rules --------------------
    # `auto` allowed by raw gate (`reject/auto_type.cpp`).
    ("fe-raw-auto-allowed", F,
     "    if re.search(r\"\\bauto\\b\", stripped):\n"
     "        reject(\"deduced type (auto)\")",
     "    if False:\n"
     "        reject(\"deduced type (auto)\")"),
    # Function-like macro allowed (`reject/function_macro.cpp`).
    ("fe-raw-func-macro-allowed", F,
     "            if m.group(2).startswith(\"(\"):\n"
     "                reject(\"function-like macro\")",
     "            if False:\n"
     "                reject(\"function-like macro\")"),
    # Arbitrary standard header allowed (`reject/std_vector.cpp`, `std_string.cpp`).
    ("fe-raw-include-any", F,
     "            if m.group(1) not in INCLUDES:\n"
     "                reject(f\"#include <{m.group(1)}>\")",
     "            if False:\n"
     "                reject(f\"#include <{m.group(1)}>\")"),
    # String literals allowed by raw gate (`reject/string_literal.cpp`).
    ("fe-raw-string-char-allowed", F,
     "        if c == '\"':\n"
     "            reject(\"string and character literals: a string literal\")",
     "        if False:\n"
     "            reject(\"string and character literals: a string literal\")"),
    # Reserved name `main` allowed (`reject/reserved_main.cpp`).
    ("fe-reserved-main-allowed", F,
     "    if name in RESERVED or name.startswith(\"lhl_\"):\n"
     "        reject(f\"reserved name {name} (the oracle harness)\")",
     "    if False:\n"
     "        reject(f\"reserved name {name} (the oracle harness)\")"),
    # Recursion and call-depth/stack bounds skipped (`reject/recursion.cpp`).
    ("fe-recursion-allowed", F,
     "def check_calls(prog: Program) -> None:\n"
     "    memo: dict[str, tuple[int, int]] = {}",
     "def check_calls(prog: Program) -> None:\n"
     "    return\n"
     "    memo: dict[str, tuple[int, int]] = {}"),
    # Unsequenced calls admitted (`reject/unsequenced_calls.cpp`).
    ("fe-unsequenced-calls-allowed", F,
     "    if len(calls) > 1:\n"
     "        reject(f\"unsequenced calls ({where}, {line_of(n)}): the evaluation order is unspecified\")",
     "    if False:\n"
     "        reject(f\"unsequenced calls ({where}, {line_of(n)}): the evaluation order is unspecified\")"),
    # Unsequenced call beside risky op admitted (`reject/unsequenced_call_risky.cpp`).
    ("fe-unsequenced-call-risky-allowed", F,
     "    if calls and any(p.risky for p in parts if p is not calls[0]):\n"
     "        reject(f\"unsequenced call and operation that may fail ({where}, {line_of(n)}): \"",
     "    if False:\n"
     "        reject(f\"unsequenced call and operation that may fail ({where}, {line_of(n)}): \""),
    # Self-initializing local admitted (`reject/self_init_cond.cpp`).
    ("fe-self-init-allowed", F,
     "            if mentions(init, d[\"id\"]):\n"
     "                reject(f\"variable {d['name']} used in its own initializer ({line_of(d)})\")",
     "            if False:\n"
     "                reject(f\"variable {d['name']} used in its own initializer ({line_of(d)})\")"),
    # Uninitialized local admitted (`reject/uninit_local.cpp`).
    ("fe-uninit-local-allowed", F,
     "            if \"init\" not in d or not d.get(\"inner\"):\n"
     "                reject(f\"declaration without an initializer ({d['name']}, {line_of(d)})\")",
     "            if False:\n"
     "                reject(f\"declaration without an initializer ({d['name']}, {line_of(d)})\")"),
    # Static local admitted (`reject/static_local.cpp`).
    ("fe-static-local-allowed", F,
     "            if d.get(\"storageClass\"):\n"
     "                reject(f\"storage class {d['storageClass']} (variable {d['name']}, {line_of(d)})\")",
     "            if False:\n"
     "                reject(f\"storage class {d['storageClass']} (variable {d['name']}, {line_of(d)})\")"),
    # ++/-- inside expression admitted (`reject/side_effect_in_expr.cpp`).
    ("fe-side-effect-in-expr-allowed", F,
     "        if op in (\"++\", \"--\"):\n"
     "            reject(f\"++ or -- inside an expression ({line_of(n)}): side effects only as statements\")",
     "        if op in (\"++\", \"--\"):\n"
     "            return self.expr(kid(n, 0))"),
    # Inline function admitted (`reject/inline_func.cpp`).
    ("fe-inline-func-allowed", F,
     "            if n.get(\"inline\"):\n"
     "                reject(f\"inline function {name}\")",
     "            if False:\n"
     "                reject(f\"inline function {name}\")"),
    # Constexpr/consteval function admitted (`reject/constexpr_func.cpp`).
    ("fe-constexpr-func-allowed", F,
     "            if n.get(\"constexpr\") or n.get(\"consteval\"):\n"
     "                reject(f\"constexpr/consteval function {name}\")",
     "            if False:\n"
     "                reject(f\"constexpr/consteval function {name}\")"),
    # Default argument on a reference parameter admitted (`reject/default_arg.cpp`).
    ("fe-default-arg-allowed", F,
     "        if (p.get(\"init\") or any(c for c in p.get(\"inner\", []) if c)) and mode != \"val\":\n"
     "            reject(f\"default argument on reference parameter {p['name']} ({qname})\")",
     "        if False:\n"
     "            reject(f\"default argument on reference parameter {p['name']} ({qname})\")"),
    # Mutable global variable admitted as a constant (`reject/global_var.cpp`).
    ("fe-global-var-allowed", F,
     "    if not block and not (qt.startswith(\"const \") or n.get(\"constexpr\")):\n"
     "        reject(f\"global variable {name} ({line_of(n)}): only const and constexpr objects\")",
     "    if False:\n"
     "        reject(f\"global variable {name} ({line_of(n)}): only const and constexpr objects\")"),
    # Volatile-qualified type admitted (`reject/volatile_var.cpp`).
    ("fe-volatile-allowed", F,
     "    if re.search(r\"\\b(volatile|restrict|__restrict|_Atomic)\\b\", qt):\n"
     "        reject(f\"qualified type {qt} ({where})\")",
     "    if False:\n"
     "        reject(f\"qualified type {qt} ({where})\")"),
    # Pointer type admitted (`reject/pointer_param.cpp`).
    ("fe-pointer-allowed", F,
     "    if \"*\" in qt:\n"
     "        reject(f\"pointer type {qt} ({where})\")",
     "    if False:\n"
     "        reject(f\"pointer type {qt} ({where})\")"),

    # --- Frontend: characters -------------------------------------------
    # Character literal off by one (`chars.cpp`).
    ("fe-char-off-by-one", F,
     "        return Ex(lit_int(\"i8\", z), (\"int\", \"i8\"), const=z)",
     "        return Ex(lit_int(\"i8\", z + 1), (\"int\", \"i8\"), const=z + 1)"),
    # Any escape admitted by the raw gate (`reject/char_hex_escape.cpp`, `char_octal_escape.cpp`).
    ("fe-raw-char-any-escape", F,
     "            m = re.match(r\"'([^'\\\\]|\\\\[ntvbrfa0\\\\'\\\"?])'\", text[i:])",
     "            m = re.match(r\"'([^'\\\\]|\\\\[^'])'\", text[i:])"),
    # Prefixed character literal admitted by the raw gate (`reject/char_prefixed.cpp`, `char_wide.cpp`).
    ("fe-raw-char-prefix-allowed", F,
     "            if i > 0 and (text[i - 1].isalnum() or text[i - 1] == \"_\"):\n"
     "                reject(\"string and character literals: a prefixed character literal\")",
     "            if False:\n"
     "                reject(\"string and character literals: a prefixed character literal\")"),
    # Digit separator not named (`reject/digit_separator.cpp`).
    ("fe-raw-digit-separator-unnamed", F,
     "            if j < i and text[j].isdigit():\n"
     "                reject(\"digit separator\")",
     "            if False:\n"
     "                reject(\"digit separator\")"),

    # --- Frontend: type aliases -----------------------------------------
    # Alias named like a standard integer type admitted (`reject/alias_int_name.cpp`).
    ("fe-alias-int-name-allowed", F,
     "    if name in INT_TYPES:\n"
     "        reject(f\"type named like a standard integer type ({name}, {line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"type named like a standard integer type ({name}, {line_of(n)})\")"),
    # Alias of a reference, pointer or function type admitted (`reject/alias_ref.cpp`, `using_alias.cpp`).
    ("fe-alias-ref-ptr-allowed", F,
     "    if \"&\" in qt or \"*\" in qt or \"(\" in qt:\n"
     "        reject(f\"typedef / using type alias of a reference, pointer or function type ({name}, {line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"typedef / using type alias of a reference, pointer or function type ({name}, {line_of(n)})\")"),
    # A function type's alias names not resolved (`aliases.cpp`: results of alias type rejected).
    ("fe-alias-unresolved", F,
     "        al = resolve_alias(base, ns)\n"
     "        if al is None:",
     "        al = None\n"
     "        if al is None:"),

    # --- Frontend: constants of static storage duration -----------------
    # Partial table not zero-filled (`constants.cpp` partial [5]).
    ("fe-const-table-no-zero-fill", F,
     "        vals += [zero_val(t[1], prog.structs)] * (t[2] - len(vals))",
     "        pass"),
    # C++20 constant << checked as signed overflow (`constants.cpp` sign_bit rejected).
    ("fe-const-shl-no-wrap", F,
     "        return a >> b if op == \">>\" else wrap(k, a << b)",
     "        return a >> b if op == \">>\" else fit(a << b)"),
    # Undefined constant initializer admitted as 0 (`reject/global_const_overflow.cpp`, `global_const_divzero.cpp`).
    ("fe-const-ub-allowed", F,
     "        if r is None:\n"
     "            reject(f\"constant initializer with undefined behaviour ({op} on {rk}, {line_of(n)})\")",
     "        if r is None:\n"
     "            r = 0"),
    # Constant conversion not wrapped (`constants.cpp` scalars: kWrapped, kNarrow).
    ("fe-const-conv-no-wrap", F,
     "                check_enum_conv(en, z, n)\n"
     "            return rk, wrap(rk, z)",
     "                check_enum_conv(en, z, n)\n"
     "            return rk, z"),
    # Block-scope static tables with the same name merged (`constants.cpp` shadowed, same_name_elsewhere).
    ("fe-const-by-name", F,
     "        if d.get(\"id\") in self.prog.globals:\n"
     "            _, t, gname, _, z = self.prog.globals[d[\"id\"]]",
     "        if d.get(\"id\") in self.prog.globals:\n"
     "            _, t, gname, _, z = next(g for g in self.prog.globals.values() if g[0] == d.get(\"name\"))"),
    # extern / inline / thread_local constants admitted (`reject/global_extern_const.cpp`).
    ("fe-const-extern-allowed", F,
     "    if sc not in (None, \"static\"):\n"
     "        reject(f\"storage class {sc} ({where})\")",
     "    if False:\n"
     "        reject(f\"storage class {sc} ({where})\")"),
    ("fe-const-inline-allowed", F,
     "    if n.get(\"inline\"):\n"
     "        reject(f\"inline variable {name} ({line_of(n)})\")",
     "    if False:\n"
     "        reject(f\"inline variable {name} ({line_of(n)})\")"),

    # --- Frontend: enums ------------------------------------------------
    # Implicit enumerator values not incremented (`enums.cpp` color_value, sign_value).
    ("fe-enum-next-not-incremented", F,
     "        nxt = z + 1",
     "        nxt = z"),
    # Fixed underlying type ignored: every such enum is an int64_t (`enums.cpp` dir_from_int [300], dir_next).
    ("fe-enum-fixed-type-ignored", F,
     "        kind = INT_TYPES[ut]",
     "        kind = \"i64\""),
    # The values of an enum without a fixed type one bit too narrow (`enums.cpp` color_cast_const: 7 of 0..7).
    ("fe-enum-range-narrow", F,
     "        bmax = (1 << max(abs(min(vals)) - 1 if min(vals) < 0 else 0, max(vals)).bit_length()) - 1",
     "        bmax = (1 << max(abs(min(vals)) - 1 if min(vals) < 0 else 0, max(vals)).bit_length() - 1) - 1"),
    # Conversions into an enum without a fixed type unchecked (`reject/enum_nonconst_conv.cpp`,
    # `enum_conv_out_of_range.cpp`, `enum_bool_conv.cpp`).
    ("fe-enum-unfixed-conv-unchecked", F,
     "                if len(to) > 2:\n"
     "                    check_enum_conv(",
     "                if False:\n"
     "                    check_enum_conv("),
    # Constant outside the values of an enum without a fixed type admitted (`reject/enum_conv_out_of_range.cpp`,
    # `enum_const_conv_out_of_range.cpp`).
    ("fe-enum-const-range-unchecked", F,
     "    if not e[\"lo\"] <= z <= e[\"hi\"]:",
     "    if False:"),
    # A constant initializer's conversion into an enum unchecked (`reject/enum_const_conv_out_of_range.cpp`,
    # `enum_const_table_out_of_range.cpp`, `enum_const_bool_out_of_range.cpp`).
    ("fe-enum-const-init-conv-unchecked", F,
     "            if en is not None:\n"
     "                check_enum_conv(en, z, n)",
     "            if False:\n"
     "                check_enum_conv(en, z, n)"),
    # Enumerator read as 0 (`enums.cpp`, `switch.cpp` calc_code).
    ("fe-enum-const-zero", F,
     "            z = ENUM_CONSTS[d[\"id\"]][0]\n"
     "            t = self.ty(n)",
     "            z = 0\n"
     "            t = self.ty(n)"),
    # Enum types not told apart in overload keys (`enums.cpp` overloads: duplicate key).
    ("fe-enum-mangle-as-int", F,
     "        return prefix + (t[2] if len(t) > 2 else t[1])",
     "        return prefix + t[1]"),
    # Enumerator constant lost through a conversion (`enums.cpp` color_cast_const rejected).
    ("fe-cast-const-dropped", F,
     "                if e.const is not None and e.rep != (\"bool\",):\n"
     "                    out.const = wrap(to[1], e.const)",
     "                if False:\n"
     "                    out.const = wrap(to[1], e.const)"),
    # Opaque or empty enum admitted (`reject/enum_opaque.cpp`, `enum_empty.cpp`).
    ("fe-enum-empty-allowed", F,
     "    if not consts:\n"
     "        reject(f\"enum without enumerators: an opaque declaration or an empty enum ({where})\")",
     "    if not consts:\n"
     "        return"),

    # --- Frontend: switch -----------------------------------------------
    # No fallthrough: only the entry item runs (`switch.cpp` classify, default_first).
    ("fe-switch-no-fallthrough", F,
     "        run = [f\"(.ite (.cmp .le (.var {ki}) {lit_int('i32', i)}) {c} .skip)\" for i, c in enumerate(codes)]",
     "        run = [f\"(.ite (.cmp .eq (.var {ki}) {lit_int('i32', i)}) {c} .skip)\" for i, c in enumerate(codes)]"),
    # default: ignored, entry past the end (`switch.cpp` classify [4], default_first [8]).
    ("fe-switch-default-ignored", F,
     "        default = next((i for i, (_, _, d) in enumerate(items) if d), len(items))",
     "        default = len(items)"),
    # Only the first case label of a chain matches (`switch.cpp` classify [3], chars.cpp vowel).
    ("fe-switch-first-label-only", F,
     "            vals.append(case_value(prog, kid(st, 0), k))",
     "            vals += [] if vals else [case_value(prog, kid(st, 0), k)]"),
    # continue in a switch body continues the switch's own loop (`switch.cpp` count_kinds, nested_continue).
    ("fe-switch-continue-own-loop", F,
     "        if t == \"loop\":\n"
     "            return \".cont\"\n"
     "        return f\"(.block [(.assign (.var {t}) (.lit (.bool true))), .brk])\"",
     "        return \".cont\""),
    # The continue flag not checked after the switch (`switch.cpp` count_kinds).
    ("fe-switch-continue-flag-unchecked", F,
     "        if uses_flag:\n"
     "            out.append(f\"(.ite (.var {fl}) {self.s_continue(n)} .skip)\")",
     "        if False:\n"
     "            out.append(f\"(.ite (.var {fl}) {self.s_continue(n)} .skip)\")"),
    # switch with an init statement admitted, the init dropped (`reject/switch_stmt.cpp`).
    ("fe-switch-init-allowed", F,
     "        if n.get(\"hasInit\") or n.get(\"hasVar\"):\n"
     "            reject(f\"switch statement with a declaration ({line_of(n)})\")",
     "        if False:\n"
     "            reject(f\"switch statement with a declaration ({line_of(n)})\")"),

    # --- Frontend: range-based for --------------------------------------
    # One iteration short (`range_for.cpp`).
    ("fe-range-for-short", F,
     "        cond = f\"(.cmp .lt (.var {i}) {lit_int('i64', at[2])})\"",
     "        cond = f\"(.cmp .lt (.var {i}) {lit_int('i64', at[2] - 1)})\""),
    # Reference loop variable copied instead of aliased (`range_for.cpp` double_in_place, cref_aliases).
    ("fe-range-for-ref-copy", F,
     "            ctx.ref_aliases[var[\"id\"]] = (elem_p, elem_p, vt, rroot)\n"
     "            first = \".skip\"",
     "            x = ctx.new_slot(var[\"id\"], vt)\n"
     "            first = f\"(.decl {x} {elem_p})\""),
    # Const reference loop variable a copy of the element taken when its iteration
    # starts (`range_for.cpp` cref_aliases: a write to its own element in the body).
    ("fe-range-for-cref-copy", F,
     "        if mode == \"val\":\n"
     "            x = ctx.new_slot(var[\"id\"], vt)",
     "        if mode != \"ref\":\n"
     "            x = ctx.new_slot(var[\"id\"], vt)"),
    # A by-value loop over a local array iterates a copy of the array taken before
    # the loop (`range_for.cpp` by_value_sees_writes: a write to a later element).
    ("fe-range-for-value-snapshot", F,
     "        if root.get(\"kind\") == \"DeclRefExpr\" and root.get(\"referencedDecl\", {}).get(\"id\") in ctx.prog.globals:",
     "        if root.get(\"kind\") == \"DeclRefExpr\" and (mode == \"val\" or\n"
     "                root.get(\"referencedDecl\", {}).get(\"id\") in ctx.prog.globals):"),
    # Range bound through a dynamic index admitted (`reject/range_for_dynamic.cpp`).
    ("fe-range-for-dynamic-allowed", F,
     "            arr_p, _, at, _, rroot, _ = place(ctx, rexpr, static_only=True)",
     "            arr_p, _, at, _, rroot, _ = place(ctx, rexpr, static_only=False)"),
    # Converting loop variable admitted (`reject/range_for_convert.cpp`).
    ("fe-range-for-convert-allowed", F,
     "        if vt != at[1]:\n"
     "            reject(f\"range-based for loop variable {name} of another type than the elements ({line_of(n)})\")",
     "        if False:\n"
     "            reject(f\"range-based for loop variable {name} of another type than the elements ({line_of(n)})\")"),
    # Init statement admitted and dropped (`reject/range_for.cpp`).
    ("fe-range-for-init-allowed", F,
     "        if inner[0]:\n"
     "            reject(f\"range-based for loop with an init statement ({line_of(n)})\")",
     "        if False:\n"
     "            reject(f\"range-based for loop with an init statement ({line_of(n)})\")"),

    # --- Frontend: default arguments ------------------------------------
    # A default argument evaluated as 0 (`default_args.cpp`).
    ("fe-default-arg-zero", F,
     "        e = self.expr(kid(n, 0))\n"
     "        if e.rep != self.ty(n):\n"
     "            raise RuntimeError(f\"internal: default argument",
     "        e = self.expr(kid(n, 0))\n"
     "        e = Ex(f\"(.lit {zero_val(e.rep, self.prog.structs)})\", e.rep)\n"
     "        if e.rep != self.ty(n):\n"
     "            raise RuntimeError(f\"internal: default argument"),

    # --- Frontend: function templates -----------------------------------
    # Template arguments dropped from keys (`templates.cpp` conversions: convert<i8,i64>
    # and convert<u16,i64> collide).
    ("fe-template-args-dropped", F,
     "                    fn.targs, fn.cxx_targs = template_args(prog, targs, n, template, ns)",
     "                    fn.cxx_targs = template_args(prog, targs, n, template, ns)[1]"),
    # Non-type template argument read as 0 (`templates.cpp` non_type, bool_param).
    ("fe-template-nttp-zero", F,
     "            z = int(r[\"value\"])\n"
     "            if t[0] != \"int\"",
     "            z = 0\n"
     "            if t[0] != \"int\""),
    # A bool template argument read as `true` only when positive: clang gives
    # `true` as the sign-extended -1, so flip<true> and flip<false> collide
    # (`template_values.cpp` flips, bools).
    ("fe-template-bool-arg-sign", F,
     "                v = \"true\" if a[\"value\"] else \"false\"",
     "                v = \"true\" if a[\"value\"] > 0 else \"false\""),
    # An enum template argument read without wrapping its literal to the
    # underlying kind: a signed char-sized enum's -128, dumped as the character
    # literal 128, falls outside the enum (`template_enums.cpp` tinies).
    ("fe-template-enum-arg-unwrapped", F,
     "            z = wrap(t[1], int(r[\"inner\"][0][\"value\"]))",
     "            z = int(r[\"inner\"][0][\"value\"])"),
    # Anonymous enum template parameter admitted, with no C++ name for its
    # argument (`reject/template_enum_anonymous.cpp`).
    ("fe-template-enum-anonymous-allowed", F,
     "            if pt[0] == \"int\" and len(pt) == 3 and pt[2].startswith(\"$\"):",
     "            if False:"),
    # Variadic template not named (`reject/template_variadic.cpp`).
    ("fe-template-variadic-unnamed", F,
     "        if p.get(\"isParameterPack\"):\n"
     "            reject(f\"variadic template {name} ({line_of(n)})\")",
     "        if False:\n"
     "            reject(f\"variadic template {name} ({line_of(n)})\")"),
    # Explicit specialization admitted (`reject/template_func.cpp`).
    ("fe-template-explicit-spec-allowed", F,
     "        if targs and template is None:\n"
     "            reject(f\"explicit template specialization {n.get('name')} ({line_of(n)})\")",
     "        if False:\n"
     "            reject(f\"explicit template specialization {n.get('name')} ({line_of(n)})\")"),
    # Other template parameter kinds admitted (`reject/template_template_param.cpp`).
    ("fe-template-params-unchecked", F,
     "    if len(params) + len(funcs) != len(inner):",
     "    if False:"),
    # if constexpr admitted (`reject/if_constexpr.cpp`).
    ("fe-if-constexpr-allowed", F,
     "        if n.get(\"isConstexpr\") or n.get(\"isConsteval\"):",
     "        if False:"),
]
