# OCaml 5.5.1 frontend classification

The complete variant constructor set of pinned `typedtree.mli`, `asttypes.mli`, and
`parsetree.mli`: 405 constructors in 72 declarations. `dump --kinds` obtains it
by parsing those installed interfaces with compiler-libs `Parse.interface`, not
from the corpus. Fully qualified names distinguish duplicate constructors.

Parsetree handled rows mean elaboration through the checked Typedtree counterpart;
raw integers and all attributes are also inspected on the Parsetree. Rejected
rows can be rejected at their enclosing construct (e.g. all class/module trees).
No AST node is accepted merely because its constructor is in the handled set.
A rejected row is enforced, not only documented: besides the translator's own
checks, the census (dump.ml `census_parsetree`/`census_typedtree`, ocaml2lhl.py
`census`) rejects any written constructor of a reachable declaration that this
table classifies rejected, type annotations included (features_test.py checks
the reachable set by program from the pinned interfaces).

| Constructor | Verdict | Policy |
| --- | --- | --- |
| `typedtree.partial.Partial` | rejected | outside slice; Partial (or enclosing unsupported construct) |
| `typedtree.partial.Total` | handled | subject to type, shape and field policies below |
| `typedtree.value.Value_pattern` | handled | subject to type, shape and field policies below |
| `typedtree.computation.Computation_pattern` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_category.Value` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_category.Computation` | handled | subject to type, shape and field policies below |
| `typedtree.pat_extra.Tpat_constraint` | handled | subject to type, shape and field policies below |
| `typedtree.pat_extra.Tpat_type` | rejected | outside slice; Tpat_type (or enclosing unsupported construct) |
| `typedtree.pat_extra.Tpat_open` | rejected | outside slice; Tpat_open (or enclosing unsupported construct) |
| `typedtree.pat_extra.Tpat_unpack` | rejected | outside slice; Tpat_unpack (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_any` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_desc.Tpat_var` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_desc.Tpat_alias` | rejected | outside slice; Tpat_alias (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_constant` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_desc.Tpat_tuple` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_desc.Tpat_construct` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_desc.Tpat_variant` | rejected | outside slice; Tpat_variant (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_record` | rejected | outside slice; Tpat_record (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_array` | rejected | outside slice; Tpat_array (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_lazy` | rejected | outside slice; Tpat_lazy (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_value` | handled | subject to type, shape and field policies below |
| `typedtree.pattern_desc.Tpat_exception` | rejected | outside slice; Tpat_exception (or enclosing unsupported construct) |
| `typedtree.pattern_desc.Tpat_or` | rejected | outside slice; Tpat_or (or enclosing unsupported construct) |
| `typedtree.exp_extra.Texp_constraint` | handled | subject to type, shape and field policies below |
| `typedtree.exp_extra.Texp_coerce` | rejected | outside slice; Texp_coerce (or enclosing unsupported construct) |
| `typedtree.exp_extra.Texp_poly` | rejected | outside slice; Texp_poly (or enclosing unsupported construct) |
| `typedtree.exp_extra.Texp_newtype` | rejected | outside slice; Texp_newtype (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_ident` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_constant` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_let` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_function` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_apply` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_match` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_try` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_tuple` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_construct` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_variant` | rejected | outside slice; Texp_variant (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_record` | rejected | outside slice; Texp_record (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_atomic_loc` | rejected | outside slice; Texp_atomic_loc (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_field` | rejected | outside slice; Texp_field (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_setfield` | rejected | outside slice; Texp_setfield (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_array` | rejected | outside slice; Texp_array (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_ifthenelse` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_sequence` | handled | subject to type, shape and field policies below |
| `typedtree.expression_desc.Texp_while` | rejected | outside slice; Texp_while (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_for` | rejected | outside slice; Texp_for (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_send` | rejected | outside slice; Texp_send (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_new` | rejected | outside slice; Texp_new (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_instvar` | rejected | outside slice; Texp_instvar (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_setinstvar` | rejected | outside slice; Texp_setinstvar (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_override` | rejected | outside slice; Texp_override (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_assert` | rejected | outside slice; Texp_assert (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_lazy` | rejected | outside slice; Texp_lazy (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_object` | rejected | outside slice; Texp_object (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_pack` | rejected | outside slice; Texp_pack (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_letop` | rejected | outside slice; Texp_letop (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_unreachable` | rejected | outside slice; Texp_unreachable (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_extension_constructor` | rejected | outside slice; Texp_extension_constructor (or enclosing unsupported construct) |
| `typedtree.expression_desc.Texp_struct_item` | rejected | outside slice; Texp_struct_item (or enclosing unsupported construct) |
| `typedtree.meth.Tmeth_name` | rejected | outside slice; Tmeth_name (or enclosing unsupported construct) |
| `typedtree.meth.Tmeth_val` | rejected | outside slice; Tmeth_val (or enclosing unsupported construct) |
| `typedtree.meth.Tmeth_ancestor` | rejected | outside slice; Tmeth_ancestor (or enclosing unsupported construct) |
| `typedtree.function_param_kind.Tparam_pat` | handled | subject to type, shape and field policies below |
| `typedtree.function_param_kind.Tparam_optional_default` | rejected | outside slice; Tparam_optional_default (or enclosing unsupported construct) |
| `typedtree.function_body.Tfunction_body` | handled | subject to type, shape and field policies below |
| `typedtree.function_body.Tfunction_cases` | handled | subject to type, shape and field policies below |
| `typedtree.record_label_definition.Kept` | rejected | outside slice; Kept (or enclosing unsupported construct) |
| `typedtree.record_label_definition.Overridden` | rejected | outside slice; Overridden (or enclosing unsupported construct) |
| `typedtree.arg_or_omitted.Arg` | handled | subject to type, shape and field policies below |
| `typedtree.arg_or_omitted.Omitted` | rejected | outside slice; Omitted (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_ident` | rejected | outside slice; Tcl_ident (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_structure` | rejected | outside slice; Tcl_structure (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_fun` | rejected | outside slice; Tcl_fun (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_apply` | rejected | outside slice; Tcl_apply (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_let` | rejected | outside slice; Tcl_let (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_constraint` | rejected | outside slice; Tcl_constraint (or enclosing unsupported construct) |
| `typedtree.class_expr_desc.Tcl_open` | rejected | outside slice; Tcl_open (or enclosing unsupported construct) |
| `typedtree.class_field_kind.Tcfk_virtual` | rejected | outside slice; Tcfk_virtual (or enclosing unsupported construct) |
| `typedtree.class_field_kind.Tcfk_concrete` | rejected | outside slice; Tcfk_concrete (or enclosing unsupported construct) |
| `typedtree.class_field_desc.Tcf_inherit` | rejected | outside slice; Tcf_inherit (or enclosing unsupported construct) |
| `typedtree.class_field_desc.Tcf_val` | rejected | outside slice; Tcf_val (or enclosing unsupported construct) |
| `typedtree.class_field_desc.Tcf_method` | rejected | outside slice; Tcf_method (or enclosing unsupported construct) |
| `typedtree.class_field_desc.Tcf_constraint` | rejected | outside slice; Tcf_constraint (or enclosing unsupported construct) |
| `typedtree.class_field_desc.Tcf_initializer` | rejected | outside slice; Tcf_initializer (or enclosing unsupported construct) |
| `typedtree.class_field_desc.Tcf_attribute` | rejected | outside slice; Tcf_attribute (or enclosing unsupported construct) |
| `typedtree.module_type_constraint.Tmodtype_implicit` | rejected | outside slice; Tmodtype_implicit (or enclosing unsupported construct) |
| `typedtree.module_type_constraint.Tmodtype_explicit` | rejected | outside slice; Tmodtype_explicit (or enclosing unsupported construct) |
| `typedtree.functor_parameter.Unit` | rejected | outside slice; Unit (or enclosing unsupported construct) |
| `typedtree.functor_parameter.Named` | rejected | outside slice; Named (or enclosing unsupported construct) |
| `typedtree.module_expr_desc.Tmod_ident` | rejected | outside slice; Tmod_ident (or enclosing unsupported construct) |
| `typedtree.module_expr_desc.Tmod_structure` | handled | handled; a module structure of translatable items, translated as qualified function names (M.f); see Modules below |
| `typedtree.module_expr_desc.Tmod_functor` | rejected | outside slice; Tmod_functor (or enclosing unsupported construct) |
| `typedtree.module_expr_desc.Tmod_apply` | rejected | outside slice; Tmod_apply (or enclosing unsupported construct) |
| `typedtree.module_expr_desc.Tmod_apply_unit` | rejected | outside slice; Tmod_apply_unit (or enclosing unsupported construct) |
| `typedtree.module_expr_desc.Tmod_constraint` | rejected | outside slice; Tmod_constraint (or enclosing unsupported construct) |
| `typedtree.module_expr_desc.Tmod_unpack` | rejected | outside slice; Tmod_unpack (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_eval` | rejected | outside slice; Tstr_eval (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_value` | handled | subject to type, shape and field policies below |
| `typedtree.structure_item_desc.Tstr_primitive` | rejected | outside slice; Tstr_primitive (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_type` | rejected | outside slice; Tstr_type (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_typext` | rejected | outside slice; Tstr_typext (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_exception` | handled | subject to type, shape and field policies below |
| `typedtree.structure_item_desc.Tstr_module` | handled | handled; a module structure of translatable items, translated as qualified function names (M.f); see Modules below |
| `typedtree.structure_item_desc.Tstr_recmodule` | rejected | outside slice; Tstr_recmodule (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_modtype` | rejected | outside slice; Tstr_modtype (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_open` | rejected | outside slice; Tstr_open (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_class` | rejected | outside slice; Tstr_class (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_class_type` | rejected | outside slice; Tstr_class_type (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_include` | rejected | outside slice; Tstr_include (or enclosing unsupported construct) |
| `typedtree.structure_item_desc.Tstr_attribute` | rejected | outside slice; Tstr_attribute (or enclosing unsupported construct) |
| `typedtree.module_coercion.Tcoerce_none` | rejected | outside slice; Tcoerce_none (or enclosing unsupported construct) |
| `typedtree.module_coercion.Tcoerce_structure` | rejected | outside slice; Tcoerce_structure (or enclosing unsupported construct) |
| `typedtree.module_coercion.Tcoerce_functor` | rejected | outside slice; Tcoerce_functor (or enclosing unsupported construct) |
| `typedtree.module_coercion.Tcoerce_primitive` | rejected | outside slice; Tcoerce_primitive (or enclosing unsupported construct) |
| `typedtree.module_coercion.Tcoerce_alias` | rejected | outside slice; Tcoerce_alias (or enclosing unsupported construct) |
| `typedtree.module_type_desc.Tmty_ident` | rejected | outside slice; Tmty_ident (or enclosing unsupported construct) |
| `typedtree.module_type_desc.Tmty_signature` | rejected | outside slice; Tmty_signature (or enclosing unsupported construct) |
| `typedtree.module_type_desc.Tmty_functor` | rejected | outside slice; Tmty_functor (or enclosing unsupported construct) |
| `typedtree.module_type_desc.Tmty_with` | rejected | outside slice; Tmty_with (or enclosing unsupported construct) |
| `typedtree.module_type_desc.Tmty_typeof` | rejected | outside slice; Tmty_typeof (or enclosing unsupported construct) |
| `typedtree.module_type_desc.Tmty_alias` | rejected | outside slice; Tmty_alias (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_value` | rejected | outside slice; Tsig_value (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_type` | rejected | outside slice; Tsig_type (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_typesubst` | rejected | outside slice; Tsig_typesubst (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_typext` | rejected | outside slice; Tsig_typext (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_exception` | rejected | outside slice; Tsig_exception (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_module` | rejected | outside slice; Tsig_module (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_modsubst` | rejected | outside slice; Tsig_modsubst (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_recmodule` | rejected | outside slice; Tsig_recmodule (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_modtype` | rejected | outside slice; Tsig_modtype (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_modtypesubst` | rejected | outside slice; Tsig_modtypesubst (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_open` | rejected | outside slice; Tsig_open (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_include` | rejected | outside slice; Tsig_include (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_class` | rejected | outside slice; Tsig_class (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_class_type` | rejected | outside slice; Tsig_class_type (or enclosing unsupported construct) |
| `typedtree.signature_item_desc.Tsig_attribute` | rejected | outside slice; Tsig_attribute (or enclosing unsupported construct) |
| `typedtree.with_constraint.Twith_type` | rejected | outside slice; Twith_type (or enclosing unsupported construct) |
| `typedtree.with_constraint.Twith_module` | rejected | outside slice; Twith_module (or enclosing unsupported construct) |
| `typedtree.with_constraint.Twith_modtype` | rejected | outside slice; Twith_modtype (or enclosing unsupported construct) |
| `typedtree.with_constraint.Twith_typesubst` | rejected | outside slice; Twith_typesubst (or enclosing unsupported construct) |
| `typedtree.with_constraint.Twith_modsubst` | rejected | outside slice; Twith_modsubst (or enclosing unsupported construct) |
| `typedtree.with_constraint.Twith_modtypesubst` | rejected | outside slice; Twith_modtypesubst (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_any` | rejected | outside slice; Ttyp_any (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_var` | rejected | outside slice; Ttyp_var (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_arrow` | handled | subject to type, shape and field policies below |
| `typedtree.core_type_desc.Ttyp_tuple` | handled | subject to type, shape and field policies below |
| `typedtree.core_type_desc.Ttyp_constr` | handled | subject to type, shape and field policies below |
| `typedtree.core_type_desc.Ttyp_object` | rejected | outside slice; Ttyp_object (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_class` | rejected | outside slice; Ttyp_class (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_alias` | rejected | outside slice; Ttyp_alias (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_variant` | rejected | outside slice; Ttyp_variant (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_poly` | rejected | outside slice; Ttyp_poly (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_package` | rejected | outside slice; Ttyp_package (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_open` | rejected | outside slice; Ttyp_open (or enclosing unsupported construct) |
| `typedtree.core_type_desc.Ttyp_functor` | rejected | outside slice; Ttyp_functor (or enclosing unsupported construct) |
| `typedtree.row_field_desc.Ttag` | rejected | outside slice; Ttag (or enclosing unsupported construct) |
| `typedtree.row_field_desc.Tinherit` | rejected | outside slice; Tinherit (or enclosing unsupported construct) |
| `typedtree.object_field_desc.OTtag` | rejected | outside slice; OTtag (or enclosing unsupported construct) |
| `typedtree.object_field_desc.OTinherit` | rejected | outside slice; OTinherit (or enclosing unsupported construct) |
| `typedtree.type_kind.Ttype_abstract` | rejected | outside slice; Ttype_abstract (or enclosing unsupported construct) |
| `typedtree.type_kind.Ttype_variant` | rejected | outside slice; Ttype_variant (or enclosing unsupported construct) |
| `typedtree.type_kind.Ttype_record` | rejected | outside slice; Ttype_record (or enclosing unsupported construct) |
| `typedtree.type_kind.Ttype_open` | rejected | outside slice; Ttype_open (or enclosing unsupported construct) |
| `typedtree.type_kind.Ttype_external` | rejected | outside slice; Ttype_external (or enclosing unsupported construct) |
| `typedtree.constructor_arguments.Cstr_tuple` | handled | subject to type, shape and field policies below |
| `typedtree.constructor_arguments.Cstr_record` | rejected | outside slice; Cstr_record (or enclosing unsupported construct) |
| `typedtree.extension_constructor_kind.Text_decl` | handled | subject to type, shape and field policies below |
| `typedtree.extension_constructor_kind.Text_rebind` | rejected | outside slice; Text_rebind (or enclosing unsupported construct) |
| `typedtree.class_type_desc.Tcty_constr` | rejected | outside slice; Tcty_constr (or enclosing unsupported construct) |
| `typedtree.class_type_desc.Tcty_signature` | rejected | outside slice; Tcty_signature (or enclosing unsupported construct) |
| `typedtree.class_type_desc.Tcty_arrow` | rejected | outside slice; Tcty_arrow (or enclosing unsupported construct) |
| `typedtree.class_type_desc.Tcty_open` | rejected | outside slice; Tcty_open (or enclosing unsupported construct) |
| `typedtree.class_type_field_desc.Tctf_inherit` | rejected | outside slice; Tctf_inherit (or enclosing unsupported construct) |
| `typedtree.class_type_field_desc.Tctf_val` | rejected | outside slice; Tctf_val (or enclosing unsupported construct) |
| `typedtree.class_type_field_desc.Tctf_method` | rejected | outside slice; Tctf_method (or enclosing unsupported construct) |
| `typedtree.class_type_field_desc.Tctf_constraint` | rejected | outside slice; Tctf_constraint (or enclosing unsupported construct) |
| `typedtree.class_type_field_desc.Tctf_attribute` | rejected | outside slice; Tctf_attribute (or enclosing unsupported construct) |
| `typedtree.item_declaration.Value` | handled | subject to type, shape and field policies below |
| `typedtree.item_declaration.Value_binding` | rejected | outside slice; Value_binding (or enclosing unsupported construct) |
| `typedtree.item_declaration.Type` | rejected | outside slice; Type (or enclosing unsupported construct) |
| `typedtree.item_declaration.Constructor` | rejected | outside slice; Constructor (or enclosing unsupported construct) |
| `typedtree.item_declaration.Extension_constructor` | rejected | outside slice; Extension_constructor (or enclosing unsupported construct) |
| `typedtree.item_declaration.Label` | rejected | outside slice; Label (or enclosing unsupported construct) |
| `typedtree.item_declaration.Module` | rejected | outside slice; Module (or enclosing unsupported construct) |
| `typedtree.item_declaration.Module_substitution` | rejected | outside slice; Module_substitution (or enclosing unsupported construct) |
| `typedtree.item_declaration.Module_binding` | rejected | outside slice; Module_binding (or enclosing unsupported construct) |
| `typedtree.item_declaration.Module_type` | rejected | outside slice; Module_type (or enclosing unsupported construct) |
| `typedtree.item_declaration.Class` | rejected | outside slice; Class (or enclosing unsupported construct) |
| `typedtree.item_declaration.Class_type` | rejected | outside slice; Class_type (or enclosing unsupported construct) |
| `asttypes.constant.Const_int` | handled | subject to type, shape and field policies below |
| `asttypes.constant.Const_char` | rejected | outside slice; Const_char (or enclosing unsupported construct) |
| `asttypes.constant.Const_string` | handled | subject to type, shape and field policies below |
| `asttypes.constant.Const_float` | rejected | outside slice; Const_float (or enclosing unsupported construct) |
| `asttypes.constant.Const_int32` | rejected | outside slice; Const_int32 (or enclosing unsupported construct) |
| `asttypes.constant.Const_int64` | rejected | outside slice; Const_int64 (or enclosing unsupported construct) |
| `asttypes.constant.Const_nativeint` | rejected | outside slice; Const_nativeint (or enclosing unsupported construct) |
| `asttypes.rec_flag.Nonrecursive` | handled | subject to type, shape and field policies below |
| `asttypes.rec_flag.Recursive` | handled | subject to type, shape and field policies below |
| `asttypes.direction_flag.Upto` | rejected | outside slice; Upto (or enclosing unsupported construct) |
| `asttypes.direction_flag.Downto` | rejected | outside slice; Downto (or enclosing unsupported construct) |
| `asttypes.private_flag.Private` | rejected | outside slice; Private (or enclosing unsupported construct) |
| `asttypes.private_flag.Public` | rejected | outside slice; Public (or enclosing unsupported construct) |
| `asttypes.mutable_flag.Immutable` | rejected | outside slice; Immutable (or enclosing unsupported construct) |
| `asttypes.mutable_flag.Mutable` | rejected | outside slice; Mutable (or enclosing unsupported construct) |
| `asttypes.atomic_flag.Nonatomic` | rejected | outside slice; Nonatomic (or enclosing unsupported construct) |
| `asttypes.atomic_flag.Atomic` | rejected | outside slice; Atomic (or enclosing unsupported construct) |
| `asttypes.virtual_flag.Virtual` | rejected | outside slice; Virtual (or enclosing unsupported construct) |
| `asttypes.virtual_flag.Concrete` | rejected | outside slice; Concrete (or enclosing unsupported construct) |
| `asttypes.override_flag.Override` | rejected | outside slice; Override (or enclosing unsupported construct) |
| `asttypes.override_flag.Fresh` | rejected | outside slice; Fresh (or enclosing unsupported construct) |
| `asttypes.closed_flag.Closed` | handled | an ordinary tuple pattern (a Parsetree Ppat_tuple field); Open (..) rejected |
| `asttypes.closed_flag.Open` | rejected | outside slice; Open (a tuple pattern with ..) rejected by the census |
| `asttypes.arg_label.Nolabel` | handled | subject to type, shape and field policies below |
| `asttypes.arg_label.Labelled` | rejected | outside slice; Labelled (or enclosing unsupported construct) |
| `asttypes.arg_label.Optional` | rejected | outside slice; Optional (or enclosing unsupported construct) |
| `asttypes.variance.Covariant` | rejected | outside slice; Covariant (or enclosing unsupported construct) |
| `asttypes.variance.Contravariant` | rejected | outside slice; Contravariant (or enclosing unsupported construct) |
| `asttypes.variance.NoVariance` | rejected | outside slice; NoVariance (or enclosing unsupported construct) |
| `asttypes.variance.Bivariant` | rejected | outside slice; Bivariant (or enclosing unsupported construct) |
| `asttypes.injectivity.Injective` | rejected | outside slice; Injective (or enclosing unsupported construct) |
| `asttypes.injectivity.NoInjectivity` | rejected | outside slice; NoInjectivity (or enclosing unsupported construct) |
| `parsetree.constant_desc.Pconst_integer` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.constant_desc.Pconst_char` | rejected | outside slice; Pconst_char (or enclosing unsupported construct) |
| `parsetree.constant_desc.Pconst_string` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.constant_desc.Pconst_float` | rejected | outside slice; Pconst_float (or enclosing unsupported construct) |
| `parsetree.payload.PStr` | rejected | outside slice; PStr (or enclosing unsupported construct) |
| `parsetree.payload.PSig` | rejected | outside slice; PSig (or enclosing unsupported construct) |
| `parsetree.payload.PTyp` | rejected | outside slice; PTyp (or enclosing unsupported construct) |
| `parsetree.payload.PPat` | rejected | outside slice; PPat (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_any` | rejected | outside slice; Ptyp_any (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_var` | rejected | outside slice; Ptyp_var (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_arrow` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.core_type_desc.Ptyp_tuple` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.core_type_desc.Ptyp_constr` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.core_type_desc.Ptyp_object` | rejected | outside slice; Ptyp_object (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_class` | rejected | outside slice; Ptyp_class (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_alias` | rejected | outside slice; Ptyp_alias (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_variant` | rejected | outside slice; Ptyp_variant (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_poly` | rejected | outside slice; Ptyp_poly (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_package` | rejected | outside slice; Ptyp_package (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_open` | rejected | outside slice; Ptyp_open (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_extension` | rejected | outside slice; Ptyp_extension (or enclosing unsupported construct) |
| `parsetree.core_type_desc.Ptyp_functor` | rejected | outside slice; Ptyp_functor (or enclosing unsupported construct) |
| `parsetree.row_field_desc.Rtag` | rejected | outside slice; Rtag (or enclosing unsupported construct) |
| `parsetree.row_field_desc.Rinherit` | rejected | outside slice; Rinherit (or enclosing unsupported construct) |
| `parsetree.object_field_desc.Otag` | rejected | outside slice; Otag (or enclosing unsupported construct) |
| `parsetree.object_field_desc.Oinherit` | rejected | outside slice; Oinherit (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_any` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.pattern_desc.Ppat_var` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.pattern_desc.Ppat_alias` | rejected | outside slice; Ppat_alias (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_constant` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.pattern_desc.Ppat_interval` | rejected | outside slice; Ppat_interval (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_tuple` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.pattern_desc.Ppat_construct` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.pattern_desc.Ppat_variant` | rejected | outside slice; Ppat_variant (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_record` | rejected | outside slice; Ppat_record (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_array` | rejected | outside slice; Ppat_array (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_or` | rejected | outside slice; Ppat_or (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_constraint` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.pattern_desc.Ppat_type` | rejected | outside slice; Ppat_type (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_lazy` | rejected | outside slice; Ppat_lazy (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_unpack` | rejected | outside slice; Ppat_unpack (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_exception` | rejected | outside slice; Ppat_exception (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_effect` | rejected | outside slice; Ppat_effect (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_extension` | rejected | outside slice; Ppat_extension (or enclosing unsupported construct) |
| `parsetree.pattern_desc.Ppat_open` | rejected | outside slice; Ppat_open (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_ident` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_constant` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_let` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_function` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_apply` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_match` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_try` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_tuple` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_construct` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_variant` | rejected | outside slice; Pexp_variant (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_record` | rejected | outside slice; Pexp_record (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_field` | rejected | outside slice; Pexp_field (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_setfield` | rejected | outside slice; Pexp_setfield (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_array` | rejected | outside slice; Pexp_array (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_ifthenelse` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_sequence` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_while` | rejected | outside slice; Pexp_while (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_for` | rejected | outside slice; Pexp_for (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_constraint` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.expression_desc.Pexp_coerce` | rejected | outside slice; Pexp_coerce (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_send` | rejected | outside slice; Pexp_send (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_new` | rejected | outside slice; Pexp_new (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_setinstvar` | rejected | outside slice; Pexp_setinstvar (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_override` | rejected | outside slice; Pexp_override (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_struct_item` | rejected | outside slice; Pexp_struct_item (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_assert` | rejected | outside slice; Pexp_assert (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_lazy` | rejected | outside slice; Pexp_lazy (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_poly` | rejected | outside slice; Pexp_poly (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_object` | rejected | outside slice; Pexp_object (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_newtype` | rejected | outside slice; Pexp_newtype (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_pack` | rejected | outside slice; Pexp_pack (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_letop` | rejected | outside slice; Pexp_letop (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_extension` | rejected | outside slice; Pexp_extension (or enclosing unsupported construct) |
| `parsetree.expression_desc.Pexp_unreachable` | rejected | outside slice; Pexp_unreachable (or enclosing unsupported construct) |
| `parsetree.function_param_desc.Pparam_val` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.function_param_desc.Pparam_newtype` | rejected | outside slice; Pparam_newtype (or enclosing unsupported construct) |
| `parsetree.function_body.Pfunction_body` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.function_body.Pfunction_cases` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.type_constraint.Pconstraint` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.type_constraint.Pcoerce` | rejected | outside slice; Pcoerce (or enclosing unsupported construct) |
| `parsetree.type_kind.Ptype_abstract` | rejected | outside slice; Ptype_abstract (or enclosing unsupported construct) |
| `parsetree.type_kind.Ptype_variant` | rejected | outside slice; Ptype_variant (or enclosing unsupported construct) |
| `parsetree.type_kind.Ptype_record` | rejected | outside slice; Ptype_record (or enclosing unsupported construct) |
| `parsetree.type_kind.Ptype_open` | rejected | outside slice; Ptype_open (or enclosing unsupported construct) |
| `parsetree.type_kind.Ptype_external` | rejected | outside slice; Ptype_external (or enclosing unsupported construct) |
| `parsetree.constructor_arguments.Pcstr_tuple` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.constructor_arguments.Pcstr_record` | rejected | outside slice; Pcstr_record (or enclosing unsupported construct) |
| `parsetree.extension_constructor_kind.Pext_decl` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.extension_constructor_kind.Pext_rebind` | rejected | outside slice; Pext_rebind (or enclosing unsupported construct) |
| `parsetree.class_type_desc.Pcty_constr` | rejected | outside slice; Pcty_constr (or enclosing unsupported construct) |
| `parsetree.class_type_desc.Pcty_signature` | rejected | outside slice; Pcty_signature (or enclosing unsupported construct) |
| `parsetree.class_type_desc.Pcty_arrow` | rejected | outside slice; Pcty_arrow (or enclosing unsupported construct) |
| `parsetree.class_type_desc.Pcty_extension` | rejected | outside slice; Pcty_extension (or enclosing unsupported construct) |
| `parsetree.class_type_desc.Pcty_open` | rejected | outside slice; Pcty_open (or enclosing unsupported construct) |
| `parsetree.class_type_field_desc.Pctf_inherit` | rejected | outside slice; Pctf_inherit (or enclosing unsupported construct) |
| `parsetree.class_type_field_desc.Pctf_val` | rejected | outside slice; Pctf_val (or enclosing unsupported construct) |
| `parsetree.class_type_field_desc.Pctf_method` | rejected | outside slice; Pctf_method (or enclosing unsupported construct) |
| `parsetree.class_type_field_desc.Pctf_constraint` | rejected | outside slice; Pctf_constraint (or enclosing unsupported construct) |
| `parsetree.class_type_field_desc.Pctf_attribute` | rejected | outside slice; Pctf_attribute (or enclosing unsupported construct) |
| `parsetree.class_type_field_desc.Pctf_extension` | rejected | outside slice; Pctf_extension (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_constr` | rejected | outside slice; Pcl_constr (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_structure` | rejected | outside slice; Pcl_structure (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_fun` | rejected | outside slice; Pcl_fun (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_apply` | rejected | outside slice; Pcl_apply (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_let` | rejected | outside slice; Pcl_let (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_constraint` | rejected | outside slice; Pcl_constraint (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_extension` | rejected | outside slice; Pcl_extension (or enclosing unsupported construct) |
| `parsetree.class_expr_desc.Pcl_open` | rejected | outside slice; Pcl_open (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_inherit` | rejected | outside slice; Pcf_inherit (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_val` | rejected | outside slice; Pcf_val (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_method` | rejected | outside slice; Pcf_method (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_constraint` | rejected | outside slice; Pcf_constraint (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_initializer` | rejected | outside slice; Pcf_initializer (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_attribute` | rejected | outside slice; Pcf_attribute (or enclosing unsupported construct) |
| `parsetree.class_field_desc.Pcf_extension` | rejected | outside slice; Pcf_extension (or enclosing unsupported construct) |
| `parsetree.class_field_kind.Cfk_virtual` | rejected | outside slice; Cfk_virtual (or enclosing unsupported construct) |
| `parsetree.class_field_kind.Cfk_concrete` | rejected | outside slice; Cfk_concrete (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_ident` | rejected | outside slice; Pmty_ident (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_signature` | rejected | outside slice; Pmty_signature (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_functor` | rejected | outside slice; Pmty_functor (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_with` | rejected | outside slice; Pmty_with (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_typeof` | rejected | outside slice; Pmty_typeof (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_extension` | rejected | outside slice; Pmty_extension (or enclosing unsupported construct) |
| `parsetree.module_type_desc.Pmty_alias` | rejected | outside slice; Pmty_alias (or enclosing unsupported construct) |
| `parsetree.functor_parameter.Unit` | rejected | outside slice; Unit (or enclosing unsupported construct) |
| `parsetree.functor_parameter.Named` | rejected | outside slice; Named (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_value` | rejected | outside slice; Psig_value (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_type` | rejected | outside slice; Psig_type (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_typesubst` | rejected | outside slice; Psig_typesubst (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_typext` | rejected | outside slice; Psig_typext (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_exception` | rejected | outside slice; Psig_exception (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_module` | rejected | outside slice; Psig_module (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_modsubst` | rejected | outside slice; Psig_modsubst (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_recmodule` | rejected | outside slice; Psig_recmodule (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_modtype` | rejected | outside slice; Psig_modtype (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_modtypesubst` | rejected | outside slice; Psig_modtypesubst (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_open` | rejected | outside slice; Psig_open (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_include` | rejected | outside slice; Psig_include (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_class` | rejected | outside slice; Psig_class (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_class_type` | rejected | outside slice; Psig_class_type (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_attribute` | rejected | outside slice; Psig_attribute (or enclosing unsupported construct) |
| `parsetree.signature_item_desc.Psig_extension` | rejected | outside slice; Psig_extension (or enclosing unsupported construct) |
| `parsetree.with_constraint.Pwith_type` | rejected | outside slice; Pwith_type (or enclosing unsupported construct) |
| `parsetree.with_constraint.Pwith_module` | rejected | outside slice; Pwith_module (or enclosing unsupported construct) |
| `parsetree.with_constraint.Pwith_modtype` | rejected | outside slice; Pwith_modtype (or enclosing unsupported construct) |
| `parsetree.with_constraint.Pwith_modtypesubst` | rejected | outside slice; Pwith_modtypesubst (or enclosing unsupported construct) |
| `parsetree.with_constraint.Pwith_typesubst` | rejected | outside slice; Pwith_typesubst (or enclosing unsupported construct) |
| `parsetree.with_constraint.Pwith_modsubst` | rejected | outside slice; Pwith_modsubst (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_ident` | rejected | outside slice; Pmod_ident (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_structure` | handled | handled; a module structure of translatable items, translated as qualified function names (M.f); see Modules below |
| `parsetree.module_expr_desc.Pmod_functor` | rejected | outside slice; Pmod_functor (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_apply` | rejected | outside slice; Pmod_apply (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_apply_unit` | rejected | outside slice; Pmod_apply_unit (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_constraint` | rejected | outside slice; Pmod_constraint (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_unpack` | rejected | outside slice; Pmod_unpack (or enclosing unsupported construct) |
| `parsetree.module_expr_desc.Pmod_extension` | rejected | outside slice; Pmod_extension (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_eval` | rejected | outside slice; Pstr_eval (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_value` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.structure_item_desc.Pstr_primitive` | rejected | outside slice; Pstr_primitive (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_type` | rejected | outside slice; Pstr_type (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_typext` | rejected | outside slice; Pstr_typext (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_exception` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.structure_item_desc.Pstr_module` | handled | handled; a module structure of translatable items, translated as qualified function names (M.f); see Modules below |
| `parsetree.structure_item_desc.Pstr_recmodule` | rejected | outside slice; Pstr_recmodule (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_modtype` | rejected | outside slice; Pstr_modtype (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_open` | rejected | outside slice; Pstr_open (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_class` | rejected | outside slice; Pstr_class (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_class_type` | rejected | outside slice; Pstr_class_type (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_include` | rejected | outside slice; Pstr_include (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_attribute` | rejected | outside slice; Pstr_attribute (or enclosing unsupported construct) |
| `parsetree.structure_item_desc.Pstr_extension` | rejected | outside slice; Pstr_extension (or enclosing unsupported construct) |
| `parsetree.value_constraint.Pvc_constraint` | handled | checked via Typedtree counterpart / raw literal check |
| `parsetree.value_constraint.Pvc_coercion` | rejected | outside slice; Pvc_coercion (or enclosing unsupported construct) |
| `parsetree.toplevel_phrase.Ptop_def` | rejected | outside slice; Ptop_def (or enclosing unsupported construct) |
| `parsetree.toplevel_phrase.Ptop_dir` | rejected | outside slice; Ptop_dir (or enclosing unsupported construct) |
| `parsetree.directive_argument_desc.Pdir_string` | rejected | outside slice; Pdir_string (or enclosing unsupported construct) |
| `parsetree.directive_argument_desc.Pdir_int` | rejected | outside slice; Pdir_int (or enclosing unsupported construct) |
| `parsetree.directive_argument_desc.Pdir_ident` | rejected | outside slice; Pdir_ident (or enclosing unsupported construct) |
| `parsetree.directive_argument_desc.Pdir_bool` | rejected | outside slice; Pdir_bool (or enclosing unsupported construct) |

## Non-constructor fields and conversions

- Guards: preserved and evaluated after the pattern, in source case order.
- Rec flags: top-level Recursive and Nonrecursive use compiler-resolved identities;
  local rec and parallel local let are rejected. Top-level bindings are functions
  only, with unique names (no module-initialization effects).
- Binder identity: Ident.unique_name (compiler stamp), numbered once per translation;
  no resolution by source spelling. Shadowing tested in patterns.ml.
- Partiality: independently reject Partial on matches/function cases/parameters;
  let and parameter patterns restricted to irrefutable var/wildcard/unit/tuples.
  Try handlers may be partial and re-raise unmatched exceptions.
- Labels/defaults/omitted arguments/newtypes/continuations/effect-case lists:
  rejected, not dropped. Tuple labels rejected. Constructor existential fields rejected.
- Attributes: ALL rejected at every Parsetree placement, including warning and
  warnerror controls, ocaml.-prefixed forms, and documentation comments.
- Type annotations: monomorphic constructor/arrow/tuple annotations only (their
  elaborated types are checked by typename()); `_`, type variables, `'a.`, `as`,
  `M.(t)`, objects, variants, packages are rejected by the census or typename().
- Extras: only ordinary type constraints; coercions/open/unpack/newtype/poly rejected.
- Types: monomorphic int/bool/unit/int list/int option/tuples, after expansion of the
  program's own type abbreviations (dump.ml: Ctype.expand_head in the structure's
  final environment, rebuilt by Envaux; Stdlib abbreviations such as Option.t are not
  expanded and stay rejected). An abstract or unknown type keeps its name and is
  rejected. No hidden conversions.
- Function values (`.fn`, `callVal`): a top-level function (of any translated unit or
  module) may be passed as an argument or inside a tuple argument, only at the full
  arity of its type, whose final result is ground; a function-typed parameter may be
  applied at that full arity. Function values cannot be let-bound, returned, stored,
  compared (=, <>, compare reject non-ground types), built by a lambda or partial
  application (local functions stay rejected). A type variable in a parameter or
  argument position is `.any` (OCaml's type checker has fixed it at each use; all
  primitives on it are rejected except passing it on, and = only on ground types).
- Modules (`Tstr_module` of `Tmod_structure`): flattened; a function inside module
  M of unit U is translated as `U.M.f` (`M.f` for the main unit). Paths resolve by
  compiler identity: the module's Ident (inside the enclosing structure) or the
  global unit name and path (from another unit). Functors, module aliases,
  constraints, unpack, first-class modules, open and include are rejected.
  Exceptions only at the main unit's top level.
- Aliases: `let f = g` / `let f = M.g` (an identifier, no extras) names the same
  translated function; it is not a definition and is not instrumented.
- Operator names: a top-level binding may be an operator (`let ( <?> ) c (o,x,y)`);
  its uses resolve by compiler identity like any other identifier (a user `+`
  shadows Stdlib's: operators.ml).
- Slices (`--slice f,g`, conformance marker `(* lhl-slice: f,g` + `*)`): only the
  reach set of the named main-unit functions is translated; the census is taken over
  exactly the translated items (dump.ml `sliced`, per item, both trees) and any
  other item is ignored. A reached identifier that is not a translated function or a
  bound variable is rejected (`identifier`), so an untranslated value cannot be
  read. Without --slice, every item must be translatable (the previous policy).
- Units (`--unit M=m.ml --compile a.mli,a.ml,... --include +unix`): dependency
  units compiled first with the pinned strict flags, their functions translated as
  `M.f`; only the reach set of the main unit's slice is emitted.
- Integers: raw Parsetree decimal string checked BEFORE using Typedtree Const_int;
  suffixes/nondecimal/underscores/out-of-range tokens rejected.
- Exceptions: top-level declarations only, no rebind/inline records; payloads use
  slice types. Duplicate/predefined exception names rejected; literal printable
  ASCII messages only. String handler payloads may only be wildcard patterns.
- Evaluation order: operands of application/tuple/constructor have at most one
  potentially raising/diverging expression; calls and div/mod/hd/tl/nth are
  conservatively potentially failing, except / and mod by a nonzero integer literal
  (total). Boolean short-circuit/if/let/sequence/match
  have ordered evaluation. Non-total sibling operands rejected.

## Library mode (`--lib`, `--lib-src`; conformance marker `(* lhl-lib:opaque,...` + `*)`)

For code in a library built by its own build system (dune): the translator reads
the `.cmt` files that build wrote (`--lib Unit --objdir ROOT=OBJDIR ...`, units
dependencies first, the main unit last; dune-mangled names such as `Core__Time_ns`),
and the source the compiler read (`cmt_sourcefile`, a text `.ml` or the binary AST a
ppx wrote, checked against `cmt_source_digest`). `--lib-src F.ml` compiles one file
here (unit `Prog`) for conformance. Everything above still holds, except:

- Identifiers resolve by the compiler's shapes (`cmt_ident_occurrences`, compiled
  with `-bin-annot-occurrences`, finished with `Shape_reduce` over the other units'
  `cmt_impl_shape`), never by spelling. An occurrence the shapes do not resolve to a
  declaration is rejected (`identifier`). Functions are named `Unit.path.f` (the main
  unit's unprefixed) and keyed by unit and uid.
- Stdlib.Sys.Immediate64 on the pinned target: a unit that includes
  `(val M.impl : S)`, where `impl` is a total `match repr with Immediate -> (module I
  : S) | Non_immediate -> (module E : S)` on `Stdlib__Sys.Immediate64.Make(I')(E').repr`
  and `I` is a structure of the same module, reads as including `I` (sys.ml:
  `repr = magic Immediate` when `word_size = 64`; amd64 pin). Its abstract `t`, and
  `Make(I')(E').t` itself, read as `int` only when `I'.t` expands to `int` in that
  unit; otherwise the type stays rejected. Any other unpacked include is rejected
  (`Immediate64 rule`). A `type t = private u` reads as `u` only when that is `int`.
- Labelled parameters (`~x`) and full applications with every label, in the
  callee's parameter order (the Typedtree's), to a translated function. Optional
  parameters, omitted or optional arguments, labelled function values and labelled
  calls to an untranslated function are rejected.
- Attributes: the optimisation and checker hints `inline inlined cold zero_alloc
  specialise specialised local` (also `ocaml.`-prefixed) with an empty payload or one
  of the bare identifiers `never always strict opt` are ignored; every other
  attribute (warnings, docs, `zero_alloc assume`, ppx leftovers) is rejected.
- `string`: only as a parameter or call argument (passed on), or a printable ASCII
  literal argument. No string operation, result, let binding or handler payload.
- Primitives (`external`, Val_prim) by primitive name: `%addint %subint %mulint
  %divint %modint %negint` (wrapping; div/mod by zero raise Division_by_zero, as
  `/` and `mod`), `%equal %notequal %lessthan %lessequal %greaterthan %greaterequal`
  (int only, as the Stdlib operators), `%boolnot %sequand %sequor`. Others rejected.
- Top-level values: an integer literal binding (raw decimal token checked) or an
  alias of one is read as its value; other values are rejected.
- A structure under a signature constraint (`module O = struct ... end : sig`, or an
  `.mli` constraint) is a scope for uids; its items are reached only by identity.
- Opaque raises (`--opaque-raise Unit.f`): a designated function (never returning
  normally, e.g. a formatted `failwiths`) is not translated; each of its full
  applications is `raise "Unit.f"` (no payload; its arguments are not translated or
  censused). The oracle runs a copy in which that function's body maps any exception
  to `Opaque "f"` and a normal return to `OPAQUE_RETURNED` (a divergence).

## Library whitelist

`Stdlib.+ - * / mod ~- abs = <> < <= > >= min max not && || @ fst snd`
(and max_int/min_int values); `Stdlib.List.length append rev hd tl nth`;
`Stdlib.raise invalid_arg failwith`; `Stdlib.compare` on int (-1/0/1, as the
pinned runtime's caml_int_compare), `Stdlib.pred succ` (wrapping). Every other
resolved path is rejected.
`#mod` is displayed by Path.name with an escaped hash on this pinned compiler.
Physical equality and all shifts are outside the slice.

## Extended slice (`ocaml2lhl.py --extended`, `Frontend/ocaml2lhl_ext.py`)

Opt-in; the classification table above and every base rejection program are unchanged
(the base frontend runs exactly as before without the flag). With the flag, these rows
are additionally handled, each fail-closed with the reasons tested in
`Conformance/extended_reject/` (`Conformance/extended_test.py`) and agreement tested in
`Conformance/extended/*.ml` (marker `(* lhl-extended` + `*)`; difftest run by
`Conformance/extended_test.py`):

- Labelled parameters and arguments (`asttypes.arg_label.Labelled`): arguments are
  matched to the callee's labels and placed in the callee's parameter order. Argument evaluation is right to left in the written order
  (pinned ocamlopt; `extended/labels.ml` `order`).
- Enums (`Tstr_type` of a non-parameterised variant whose constructors are all constant,
  or an abbreviation): `Val.ctor`, `Ty.enum`, constant constructor expressions and
  patterns, `=`/`<>` on them. Any constructor with arguments, records, open or
  parameterised types are rejected.
- Or-patterns (`Tpat_or`) of binder-free alternatives (int constants, enum constructors).
- Externals (`Tstr_primitive`) and identifiers resolved by their primitive (the
  compiler's `val_kind`), from any path: `%addint %subint %mulint %divint %modint
  %negint %equal %notequal %lessthan %lessequal %greaterthan %greaterequal %boolnot
  %lslint %lsrint %andint %orint %array_safe_get %identity %sequand %sequor %field0
  %field1 %ignore %raise`. Any other primitive is rejected (`primitive %x`).
- `lsl`/`lsr` only with a literal amount in [0, 62]; `land`/`lor` on int.
- Literal int arrays (`Texp_array`) only as the argument of an `%identity` external of
  type `int array -> int array|iarray` (a read-only table): `Val.arr`; reads by
  `%array_safe_get` raise `Invalid_argument` (message hidden) outside [0, length).
- `assert e` (`Texp_assert`): `Assert_failure (file, line, col)` of the assert expression,
  the file as the compiler records it (`#` line directives respected).
- Handlers `with _x -> e` binding an unused `_`-prefixed variable (uses rejected).
- Local functions (`let [rec] f ... in`): lambda-lifted to `outer.f` with the captured
  immutable variables as leading parameters (captured functions rejected); closed
  lambdas as function-value arguments (`outer.lambdaN`); capturing lambdas rejected.
- Local `let open M in e` of a module path (`open!` rejected); module aliases
  `module P = M`.
- Top-level values: translated as 0-ary functions; `let t = <table> in fun ...`.
- Strings: literals (printable ASCII) and `Stdlib.Printf.sprintf`/`string_of_int` results
  as values that are only passed on (`Ty.str`, `Val.message`/`Val.hidden`).
- Printf raises: `invalid_argf fmt args... ()`/`failwithf ...` where the head is a
  definition checked structurally to be `ksprintf (fun s () -> invalid_arg s|failwith s)`:
  `raise Invalid_argument|Failure` with a hidden message. In extended programs every
  Invalid_argument/Failure message is hidden on both sides (the oracle prints
  `<hidden>`), so literal `invalid_arg "m"` translates alike.
- Attributes with no effect on the pinned compiler: `[@inline]`, `[@inline never|always]`,
  `[@inlined]`, `[@cold]`, `[@zero_alloc]` with only `assume`, `never_returns_normally`,
  `strict`, `opt` (Jane Street's static allocation check). All others stay rejected.
- Integer literals with `_` separators and hex, range-checked.
- Top-level identifiers up to 64 characters (base: 32; a size bound).
- `let t = [| int literals |] in fun ... ->` at top level with a *mutable* array (no
  `%identity` conversion) when every use of `t` in the body is the array of a
  bounds-checked read `t.(i)` (`%array_safe_get`): no code can write it or let it escape,
  so it is the read-only `Val.arr`. Any other use rejects (`extended_reject/table_*.ml`).
  Evidence: `extended/tables.ml`.
- Census additionally accepts: Labelled, Texp/Pexp_assert, Texp/Pexp_array, Tpat/Ppat_or,
  Texp/Pexp_struct_item, Tstr/Pstr_open, Tmod/Pmod_ident, Tstr/Pstr_type,
  Tstr/Pstr_primitive, Ptyp/Ttyp_any (format6 annotations are not censused at all),
  Const_string, Const_char (format literals only; never translated); with `--closures`,
  Omitted.
  - Closures (`--closures`, with `--extended`): `Val.closure name pre post`, applied by
  `callVal` as `name (pre ++ args ++ post)`. A lambda capturing variables of the
  enclosing function (`fun d -> not (is_bd ~is_holiday d)`) and a local function capturing
  a function-valued variable are lambda-lifted with the captured variables as leading
  parameters, their value the closure over those variables (`.closure name caps []`). A
  partial application of a top-level function as an argument (`f ~l:x`, the compiler's
  `Omitted` arguments; also a prefix of the parameters, which the compiler writes
  without `Omitted`) omits one contiguous block of parameters, the given ones variables
  or int literals: `.closure f pre post`. Rejected (`extended_reject/`): non-contiguous
  omissions, computed arguments of a partial application, a partial application bound
  to a variable (a function-typed let) (a local function called inside a lambda is lifted
  with its captured variables, see the sorting forms); without `--closures` all of these stay rejected
  (`Omitted`, `lambda capturing variables`, `captured function value`). Evidence:
  `extended/closures.ml` (29 cases), mutants closure-order, closure-post, lambda-caps.
- Call depth per program (`--depth-limit N`, marker `(* lhl-depth: N` + `*)`):
  `Program.depthLimit := some N` replaces `callDepthLimit` for that program; the oracle's
  depth-counted copy counts to the same N, and counts every function expression in a body
  (local functions and lambdas are frames in Lean). N ≤ 2^22 (the oracle runs
  4194303-deep tail walks within its 1 GiB fiber stack). Evidence: `extended/depth_limit.ml`
  (7 cases at N = 3000), mutant depth-program.
- Optional parameters (`asttypes.arg_label.Optional`): `?x` (the parameter is the option
  value, `Ty.opt t`; `int option` stays `Ty.option`) and `?x:(p = d)` (`Tparam_optional_default`)
  with `d` a constant (int literal or constant enum constructor; anything else rejected,
  `optional parameter default`): the body is prefixed by `let p = match x with Some v -> v |
  None -> d`. Applications must be full: the Typedtree has elaborated each optional argument
  into `Some e`, a ghost `None` or an option passed on (`?x`), all translated as ordinary
  arguments in the callee's order; omitted (partial) applications stay rejected
  (`extended/optional.ml`, `extended_reject/optional*.ml`).
- Immutable records (`Ttype_record`, regular representation, no parameters): values are
  `Val.tuple` of the fields in declaration (= block position) order, `Ty.tuple`; record
  construction `{l1 = e1; ...}` (`Texp_record`, every field given, evaluated right to left in
  declaration order like a tuple: `extended/records.ml` `order`) and record patterns
  (`Tpat_record`, omitted fields are wildcards). Rejected: `{e with ...}` (`record update`),
  field access `e.l` (`Texp_field`), mutable fields, `Ttyp_poly` other than the monomorphic
  wrapper `Ttyp_poly ([], t)` the typer puts on field types (not censused).
- `let x = e in fun ...` at top level where `e` is a closed call of total translated functions
  on constants: `x` becomes a 0-ary function `f.x` (OCaml evaluates `e` once; `e` is pure and
  total, so evaluating it at each use is the same).
- Aliases under a type constraint (`let x : t = M.y`) are aliases.
- Polymorphic variants of constant tags (Base's int_math.ml): a closed row all of whose
  possible tags are constant (`[< `Down | `Nearest | `Up | `Zero > `Nearest ]`, dump.ml
  `poly_tags`) is `Ty.enum` of its tags, sorted, written with the backquote; a tag expression
  `` `A `` (`Texp_variant`) is `.ctor "`A"`, a tag pattern (`Tpat_variant`) the constructor
  pattern, also in or-patterns and as an optional parameter's constant default
  (Base's `round ?(dir = `Nearest)`). Rejected: open rows (`[> ...]`: a let-bound tag, whose
  type the pattern typer leaves open; a wildcard over tags), tags with arguments, type
  annotations `[ `A | `B ]` (`Ptyp_variant`). Evidence: `extended/polyvariants.ml` (17 cases),
  `extended_reject/polyvariant_{open,arg,annot,wild}.ml`, mutants polyvar-tag, polyvar-pat.
- Hidden arguments (`--hidden-arg F:G1:G2...`, marker `(* lhl-hidden-arg: F:G1:G2` + `*)`;
  Base's int_math.ml): each full application of the one-parameter top-level function F
  (e.g. a text model `let raise_s _ = raise Raise_s` of Base's `Error.raise_s`) passes
  `.const .hidden` instead of translating its argument; F's parameter must admit it (a type
  variable, `.any`; `callFunc` checks `admitsList`, so another type is a stuck run). The
  argument must be a formatting value: int/string constants, variables, tuples, `::`/`[]`
  and full applications of the designated formatters G1, G2... (not translated, not
  reached). Its evaluation is assumed total and pure (the formatters' real counterparts,
  e.g. `Sexp.message`, `sexp_of_int`, are a reviewed contract of the project using the
  flag), so dropping it changes no outcome. Rejected: any other argument form
  (`hidden argument`), a call of a non-designated function (`hidden argument formatter`).
  Evidence: `extended/hidden_args.ml` (8 cases), `extended_reject/hidden_arg_{formatter,expr}.ml`,
  mutant hidden-arg-call.
- Evaluation order: operands with several possibly raising expressions are accepted;
  the pinned compiler's order is right to left, as the interpreter's (`extended/labels.ml`).
- Algebraic data types (`--adt`, with `--extended`, marker `(* lhl-adt` + `*)`;
  Base's map.ml): a variant type with any parameters, regular representation, no GADT
  constructor and no mutable inline field, with constructors carrying arguments (Base's
  `('k, 'v) Map.Tree0.t`). A constant constructor `C` is `.ctor "C"`; `C (a, b)` and
  `C { f1; f2 }` are `.tuple [.ctor "C", a, b]` / `.tuple [.ctor "C", f1, f2]` (inline
  fields in declaration = block order). No Lean change: structural equality and pattern
  matching on that encoding are OCaml's (a constant constructor is never a tuple; two
  blocks match iff their constructor and arguments match). The type is `.any` (OCaml's
  typing fixes it); so is a list of anything but int. Constructor arguments are evaluated
  right to left (the pinned compiler, as for tuples; `extended/adts.ml` `order`,
  `order_inline`). Patterns: constant constructors, constructor patterns over tuple
  arguments, inline record patterns (omitted fields wildcards, `_` for all), nested, in
  or-patterns when binder-free. Parameterised immutable records (`'a With_length.t`) as
  tuples. Record field access `e.l` on an immutable regular record (`let (_, .., x, ..) = e
  in x`). Simultaneous `let p1 = e1 and p2 = e2 in b`: nested lets in source order (the
  compiler's order, `let_and`). `%raise_notrace` externals are `raise` (no backtrace is
  modelled). A function-valued argument chosen by a guard-free match whose arms are all
  lambdas (`~compare_key:(match into with `Left -> fun y -> ... | `Right -> ...)`): the
  match over the lambdas' closures. Hidden arguments additionally accept `x |> g` and `g x`
  where g is a function-valued variable whose source name is a designated formatter (the
  caller's converter, e.g. Base's `sexp_of_key`: the same reviewed totality/purity
  contract), and constructor applications of an ADT. Top-level names may contain `'`
  (`set'`; only ever a Lean string). Rejected (`extended_reject/adt_*.ml`,
  `let_and_noadt.ml`): `=`/`<>` on values containing an ADT or record (a function inside
  raises at run time), an inline record bound as a whole, GADTs, mutable inline fields,
  function values stored in constructors, guarded matches of lambdas, formatter variables
  not designated, simultaneous let without `--adt`. Evidence: `extended/adts.ml` (48
  cases: an AVL insert with rebalancing, fold with a closure, tuple and inline-record
  constructors, guards, evaluation order, depth bound at 300 frames), `extended/adts2.ml`
  (19 cases), mutants adt-inline-order, adt-pat-tag, adt-tuple-args, let-and-order,
  field-pos, raise-notrace, match-lambda-arms, list-any (all killed).
- Mutable state (`--heap`, with `--extended --closures --adt`, marker `(* lhl-heap` + `*)`;
  Core's Doubly_linked and Union_find). The run state carries a heap
  (`State.heap`: a list of blocks, a location is an index, blocks are only appended) and
  the top-level values (`State.globals`). A record type with at least one mutable field
  (regular representation; Stdlib's `'a ref` is one, one field) is a heap block, typed
  `.any` and dumped as `["mrecord", path, nfields]` without expanding its fields (such
  types are recursive). Construction `{ f1 = a1; ... }` is `.alloc` (fields right to left,
  then a new block: `extended/heap.ml` `alloc_order`); `e.f` (mutable or not) is `.field e
  pos`; `e.f <- v` is `.setField e pos v`, evaluating v then e (`set_order`,
  `field_order`); `ref`/`!`/`:=` (%makemutable, %field0 on a heap block, %setfield0) are
  the one-field case. `let rec x = { ... } in b` whose fields are variables (x itself or one
  in scope) or int constants is `.allocRec` (a block is allocated first, as the compiler's
  dummy-block update). `==`/`!=` (%eq, %noteq) only on heap blocks and immediate types
  (int, bool, unit, enums): `.physEq` compares locations or immediate values. `p as x`
  (`.alias`). Exceptions as values: a handler or `exception x` case may bind the exception
  (`Val.exn`), `raise x` re-raises it (`.raiseVal`); `match e with ... | exception p -> ...`
  is `.matchExc` (value cases are not under the handler: `body_not_handled`). Top-level
  non-function values are evaluated once, in source order, when the program starts
  (`Program.inits`, `run`/`start`; `.global`), never at each use; a function allocating or
  mutating is not "total" (so never evaluated at each use either). Binder-free or-pattern
  alternatives of any shape (`([] | [_]) as res`). Also accepted with `--heap` only: an
  open row of constant polymorphic-variant tags (`[> `Merged | `Same_already ]`, an
  unannotated result; dumped `openpoly`, typed `.any`), locally abstract types (`fun (type
  a) () -> ...`, type-level only), parameterised type abbreviations, function values with a
  polymorphic result (`Option.map ~f:Elt.value`), and up to 512 translated functions (a
  size bound). Rejected (`extended_reject/heap_*.ml`): mutable record update `{ c with
  ... }`, `==` on tuples or lists (physical equality of immutable blocks is unspecified),
  `=` on heap blocks, a recursive value field that computes (`{ v = g x; next = t }`) and
  any other `let rec` value, patterns over mutable records (their fields are read by
  expressions only), arrays, loops and `lazy`, and all of the above without `--heap`.
  Evidence: `extended/heap.ml` (35 cases: refs, evaluation order of allocation and
  assignment, physical equality, recursive records, a cyclic doubly linked list, a
  union-find with path compression and as-patterns, re-raise with cleanup, exception
  cases, heap effects surviving an exception, top-level values computed once and in
  order), mutants heap-setfield-order, heap-write-lost, heap-alloc-shared,
  heap-physeq-loc, heap-allocrec-self, heap-matchexc-body, heap-excpat-var, heap-alias,
  heap-init-order, heap-field-pos (all killed).
- Strings, bytes, mutable arrays and loops (`--strings`, with `--extended --closures --adt
  --heap`, marker `(* lhl-strings` + `*)`; Base's string.ml). Values: a
  string is `Val.str` (its bytes, each in [0, 256)), a char the immediate `.int c` (`Ty.char`
  admits [0, 256)); string literals of any bytes (`.str`), char constants in expressions and
  patterns (`'a'..'z'` is the typer's or-pattern of constants; dump.ml writes `Const_char`'s
  code). Primitives by name: `%string_length`, `%string_safe_get` (Invalid_argument outside),
  `%string_unsafe_get` (outside: a stuck run, the native code reads out of bounds),
  `caml_create_bytes` (a heap block of unwritten bytes `Val.uninit`; Invalid_argument when
  n < 0 or n > Sys.max_string_length = 2^57-9), `%bytes_length`, `%bytes_safe_get/set`,
  `%bytes_unsafe_get/set` (unwritten byte read: stuck), `caml_blit_string` (no runtime checks:
  any part outside either buffer, a negative length or a frozen destination byte is stuck),
  `%bytes_to_string` (`Bytes.unsafe_to_string`: the bytes as a string, every byte written or
  stuck, and the buffer FROZEN: `Val.frozen` cells, every later access stuck, so Base's
  `~no_mutation_while_string_reachable` contract is checked, not assumed), `caml_make_vect`
  (an array block; Invalid_argument when n < 0 or n > Sys.max_array_length = 2^54-1),
  `%array_length`, `%array_unsafe_get/set` (outside: stuck), `%array_safe_set`,
  `%array_safe_get` (`.get`, on array blocks too), `%compare` on ints and chars
  (`caml_int_compare`), `%identity` char -> int (`.ident`) and int -> char (`.unsafeChr`,
  stuck outside [0, 256)), `caml_csel_value` (`.select`, Base's `Bool0.select`: a C stub of
  ocaml_intrinsics_kernel v0.17.3 that the oracle cannot link; its object code in the opam
  build is `sar %rdi; mov %rdx,%rax; test %edi,%edi; cmovne %rsi,%rax; ret`, i.e. `if b then x
  else y`). Labelled
  externals take their arguments in the external's parameter order. Every array type is
  `.any` (a heap block or a literal table). Loops: `while c do b done` (`.whileLoop`: c
  before each iteration, also the last) and `for i = lo to|downto hi do b done`
  (`.forLoop`: lo then hi evaluated once, the pinned compiler's order; an empty range runs
  nothing; the index is an immutable variable, also when written `_`; `for i = max_int - 2
  to max_int` stops without wrapping). Program forms: function values wherever OCaml's
  typing gives a function type (returned by a function, chosen by a match, let-bound,
  lambdas in match arms, options of functions, an optional parameter's default naming a
  top-level function); a computed head applied (`(pick k) c`: the arguments, then the
  head); top-level partial applications `let f = g ~l:c` of a translated g with constant
  (bool, int, `Some c`/`None`) or top-level-function arguments, translated as f of g's
  omitted parameters calling g (and, when g returns a function, applying the result to the
  rest of f's parameters; a partial application of such an f is rejected); partial
  applications with optional and computed arguments inside bodies (evaluated when the
  closure is built, right to left, as `.closure`); top-level chains of local functions
  `let f = let g1 = fun .. in let rec g2 = fun .. in <fun | gi>` (lifted; a final gi is f
  itself); local functions as function values (their closure); printf raises whose
  arguments may raise (evaluated right to left for their effects, then the hidden raise);
  exception or-patterns in handlers (`with Not_found_s _ | Not_found ->`, `excPat .or`);
  polymorphic variants with arguments (`` `char c `` is `.tuple [.ctor "`char", c]`, as
  --adt); an immutable record field in an hidden argument; `[@tail_mod_cons]` functions with
  the TMC evaluation order (the other argument of a constructor holding the recursive call
  is evaluated first: `let tmp = arg in C (tmp, call)`; at most one effectful other argument;
  the oracle leaves such functions uncounted by its depth instrumentation, which would take
  the calls out of TMC position), and the attributes `[@nontail]`, `[@tailcall]`,
  `[@local never]`, `[@specialise never]` (dump.ml `soft`: rejected without --strings).
  Rejected (`extended_reject/strings_*.ml`): string patterns, `%bytes_of_string`,
  `%string_unsafe_set`, float arrays, partial primitive applications, `==` on strings,
  ordering on strings, writes to literal tables, the attribute payloads not listed, and all
  of the above without --strings (`Texp_for`, `primitive %string_safe_get`,
  `attributes nontail`). Evidence: `extended/strings.ml` (91 cases: literals of every byte,
  safe/unsafe reads, char ranges, while/for order and bounds, Bytes create/blit/convert,
  arrays, a KMP table and search), `extended/strings2.ml` (45 cases: the program forms
  above, TMC order, printf argument order, head order), 13 rejection programs, the stuck
  runs the oracle cannot show as kernel checks (`Tests/Interp.lean`: unsafe reads outside,
  unwritten bytes, writes after `unsafe_to_string`, blits outside or negative), mutants
  str-get-off, str-get-bound, blit-src-off, blit-dst-off, cell-set-lost, create-max,
  make-vect-neg, while-cond-once, for-order, for-exclusive, for-down-dir, escaped-octal,
  char-pattern, string-literal-bytes, for-index, char-code-mask, tmc-order,
  printf-effects-order, excpat-or, polyvariant-arg, partial-wrapper-bool,
  local-chain-final, compare-char (all killed).
- Sorting forms (`--sort`, with `--strings`, marker `(* lhl-sort` + `*)`;
  Base's binary_search.ml, array.ml sorting and Stdlib's Array.stable_sort). A primitive used
  as a function value (`~get` and `~length` bound to `Array.get`/`Array.length` through
  aliases: Base's Binary_searchable.Make1 instance) is the closed wrapper the compiler
  eta-expands it to, `fun x1 .. xn -> prim x1 .. xn`, emitted once as the function
  `<prim>/<n>` (admitted: `%array_length`, `%array_safe_get`, `%array_unsafe_get`,
  `%array_safe_set`, `%array_unsafe_set`, `%string_length`, `%string_safe_get`,
  `%string_unsafe_get`, `caml_string_compare`, whose results depend on the values only; the
  wrapper is one more call frame in Lean than natively, so near the call-depth bound Lean may
  report `RESOURCE` where the native run does not, never the converse). `incr r` / `decr r`
  (`%incr`/`%decr`) on a variable `r`: `.setField r 0 (r.0 ± 1)`, wrapping. Local mutual
  recursion `let rec f1 = fun .. and f2 = fun .. in b` (Base's `dual_pivot_partition`
  loop/cont): each fi lambda-lifted to `outer.fi` taking the group's captured variables (the
  union over the group, in first-use order) as leading parameters, so each calls each with
  them; nested groups and local functions inside them lift alike. `caml_array_make`
  (Stdlib's `Array.make`: `.makeVect`; in the 5.5.1 runtime `caml_make_vect` is the
  backward-compatible name of `caml_array_make`, runtime/array.c:333-336).
  `caml_array_blit` (`.arrBlit`, Stdlib's `Array.unsafe_blit`: no runtime checks, so any part
  outside either array or a negative length is a stuck run; the elements are read before any is
  written, memmove semantics on one array). `caml_string_compare` (`.compare` on two strings:
  byte-wise lexicographic, a proper prefix first, -1/0/1). Rejected
  (`extended_reject/sort_*.ml`): other primitives as function values (`%compare`, `%equal`:
  type-dependent), `incr`/`decr` of a computed ref, a recursive group with a non-function
  binding, and all of the above without `--sort` (`identifier length`, `simultaneous let`,
  `primitive %decr`, `primitive caml_array_blit`, `primitive caml_string_compare`).
  In all modes with --closures: a local function that calls or names another lifted local
  function is lifted over that function's captured variables too (Base's
  `binary_search_segmented`: `is_right x = not (is_left x)`, `is_left` capturing `segment_of`),
  and a lambda calling such a function is accepted (sort.ml `via_lambda`).
  Evidence: `extended/sort.ml` (75 cases: wrappers of every admitted kind incl. raising
  ones, string compare on prefixes and bytes >= 128, incr/decr wrapping, mutual recursion
  with differing and function-valued captures, a dual-pivot loop/cont with a nested scan,
  blits overlapping both ways and across arrays, a string insertion sort and binary search
  through function values), 9 rejection programs, mutants arrblit-overlap, arrblit-dst,
  strcompare-prefix, strcompare-byte, eta-args, decr-incr, group-caps, array-make,
  caps-transitive (all killed).
- **`--intconv`** (with `--sort`; Base's int_conversions.ml,
  int_string_conversions.ml and the Int/Int32/Int64/Nativeint string conversions): boxed
  integers `int32`, `int64`, `nativeint` (amd64: 64 bits) as `.int` values of their width
  (`Ty.int32`/`int64`/`nativeint` admit their two's complement ranges; OCaml's typing keeps them
  apart from `int`); their literals (`0x80000000l`, `0L`, `1n`: the compiler's value, dump.ml);
  the primitives `%intN_of_int`/`%intN_to_int`/`%int64_of_int32`/... (`.sext n` wrapping into n
  bits, widenings `.ident`), `%intN_neg/add/sub/mul` (`.negN`/`.addN`/... wrapping),
  `%intN_and/or/xor` (on the n-bit two's complement), `%intN_lsl/lsr/asr` and `%lslint`/`%lsrint`
  by computed amounts (outside [0, n) a stuck run: unspecified in OCaml); ordering, `compare` and
  equality on them. The runtime's `caml_format_int` / `caml_int32_format` / `caml_int64_format` /
  `caml_nativeint_format` with a literal `"%d"` or `"%x"` (`.format n`; `%x` of an `int` prints
  its 63-bit pattern, `Unsigned_long_val`), `caml_int_of_string` / `caml_int32_of_string` /
  `caml_int64_of_string` / `caml_nativeint_of_string` (`.parseInt n`: runtime/ints.c
  parse_intnat transcribed, `parseIntnat`), `caml_lex_engine` (`.lexEngine`: runtime/lexing.c on a
  lexing-table tuple and a lexbuf heap block, registers written back also on failure),
  `caml_blit_bytes` (`.blitBytes`), Base's clz stubs (`.clz n`; the int one on the tagged word,
  total; at 0 a stuck run: `__builtin_clz(0)` is undefined). `Printf.sprintf` of a literal format
  of exactly one `%d`/`%x` conversion with the size letter of its argument's type (checked on the
  format AST and string) as `.format n`, and `Scanf.sscanf s "%x" Fn.id` (`%lx`, `%Lx`, `%nx`; the
  continuation an `%identity` external) as `.scanHex n`: library models of CamlinternalFormat and
  Scanf (TRUST: the slice's only uses; `.scanHex` is stuck outside non-empty hexadecimal digit
  strings, the domain conformance covers). Top-level function values computed by local lets
  (`let f = let min = .. in fun x -> ..`: a top-level value, applied by `.callVal`), `let module
  L = M in e` (an alias of a module path), the empty array `[||]` (an empty block), char-constant
  defaults of optional parameters. Semantics (Interp.lean): `Bytes.unsafe_to_string` of a buffer
  with unwritten bytes converts them to the state's `junk` bytes (`State.junk`, default 0; a
  proof about such code holds for every junk): Base's String.filter does
  so and keeps only the written prefix. Rejected (`extended_reject/intconv_*.ml`): all of these
  without `--intconv` (`primitive %int32_to_int`, `decimal integer literal`, `primitive
  caml_lex_engine`), integer formats with flags/width or not literal (`integer format`, `sprintf
  format`), `%X`, sscanf with another conversion or continuation, unmodelled boxed-integer
  primitives (`%int32_div`), ordering on tuples, non-empty array literals outside tables.
  Evidence: `extended/intconv.ml` (585 cases vs ocamlopt 5.5.1: every conversion, wrapping
  arithmetic, shifts at 0/1/n-1, ordering, formats of edge values, 72 strings through the four
  parsers incl. prefixes, underscores, signs, ranges, NUL, sscanf at and past 2^n),
  `extended/lexing.ml` (71 cases: Base's hex lexer tables regenerated by the pinned ocamllex and
  a backtracking/longest-match/eof lexer, refill reentry, lexbuf registers), `extended/junk.ml`
  (38 cases: Base's String.filter), 12 rejection programs, `Tests/Interp.lean` kernel checks
  (clz at 0 and edges, shifts outside range, sscanf outside its domain, the lexer outside its
  tables, junk bytes), mutants sext-width, addn-nowrap, asrn-trunc, lsrn-signed,
  format-hex-signed, format-dec-sign, parse-unsigned-bound, parse-neg-bound,
  parse-underscore-first, parse-prefix-u, parse-overflow, scan-bound, lex-refill, lex-backtrack,
  lex-eof-erase, lex-short-sign, blitbytes-src, intconv-literal, sprintf-width, junk-stuck,
  letmodule-target, char-default, stdlib-shadow-hidden, topvalue-callval (all killed).
