(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)

(* Compiler-libs 5.5.1 only. Unsupported nodes retain their constructor name. *)
open Typedtree
let s x =
  let b = Buffer.create (String.length x + 2) in
  Buffer.add_char b '"';
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 || Char.code c > 126 ->
        Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) x;
  Buffer.add_char b '"'; Buffer.contents b
let arr xs = "[" ^ String.concat "," xs ^ "]"
let obj xs = "{" ^ String.concat "," (List.map (fun (k,v) -> s k ^ ":" ^ v) xs) ^ "}"
let node k xs = obj (("k",s k)::xs)
let flag b = if b then "true" else "false"
let id i = s (Ident.unique_name i)
(* The environment of the structure being dumped (Envaux, from the cmt's summary and
   load path): the program's type abbreviations (type year = int, Utils.Int.t = int) are expanded
   by the compiler's own Ctype.expand_head; an abstract or unknown constructor keeps
   its name, which the translator rejects. *)
let tenv = ref Env.empty
let cur_env = ref Env.empty
(* Path.head asserts on functor applications: the head of the functor's path *)
let rec phead = function
  | Path.Pident id -> id
  | Path.Pdot (p, _) | Path.Pextra_ty (p, _) | Path.Papply (p, _) -> phead p
let expand t =
  match Types.get_desc t with
  | Types.Tconstr (p,_,_) when Path.same p Predef.path_int || Path.same p Predef.path_bool
      || Path.same p Predef.path_unit || Path.same p Predef.path_list
      || Path.same p Predef.path_option || Path.same p Predef.path_string -> t
  (* Only the program's own abbreviations: a Stdlib one (Option.t) keeps its name. *)
  | Types.Tconstr (p,_,_) when Ident.name (phead p) = "Stdlib"
      || String.starts_with ~prefix:"Stdlib__" (Ident.name (phead p)) -> t
  | Types.Tconstr _ ->
      (* The expression's own environment first (an abbreviation local to a module, such as
         Doubly_linked's [Header.t] seen as [t] inside [Header]), else the structure's. *)
      let e = (try Ctype.expand_head !cur_env t with _ -> t) in
      if e != t then e else (try Ctype.expand_head !tenv t with _ -> t)
  | _ -> t
let label = function
  | Asttypes.Nolabel -> "" | Asttypes.Labelled x -> "~" ^ x | Asttypes.Optional x -> "?" ^ x
(* A variant type all of whose constructors are constant, in declaration order: an enum. *)
let enum p =
  if Path.same p Predef.path_unit || Path.same p Predef.path_bool then None else
  match (try Env.find_type p !cur_env with Not_found -> Env.find_type p !tenv) with
  | { Types.type_kind = Types.Type_variant (cs, _); type_params = []; _ }
    when List.for_all (fun (c : Types.constructor_declaration) ->
      c.cd_args = Types.Cstr_tuple [] && c.cd_res = None) cs ->
      Some (List.map (fun (c : Types.constructor_declaration) -> Ident.name c.cd_id) cs)
  | _ -> None
  | exception Not_found -> None
(* A record type, all fields immutable, regular (boxed) representation: its fields in
   declaration (= block position) order, with their declared types (a parameter of a
   parameterised record is a type variable there). *)
let record p =
  match (try Env.find_type p !cur_env with Not_found -> Env.find_type p !tenv) with
  | { Types.type_kind = Types.Type_record (ls, Types.Record_regular); _ }
    when List.for_all (fun (l : Types.label_declaration) -> l.ld_mutable = Asttypes.Immutable) ls ->
      Some (List.map (fun (l : Types.label_declaration) -> (Ident.name l.ld_id, l.ld_type)) ls)
  | _ -> None
  | exception Not_found -> None
(* A closed polymorphic variant row all of whose possible tags are constant
   (`[< `Down | `Nearest | `Up | `Zero > `Nearest ]`): its tags, sorted, written with the
   backquote. An open row, a tag with an argument or a conjunctive tag gives None. *)
let poly_tags_any row =
  let rec go row =
    let Types.Row r = Types.row_repr row in
    match Types.get_desc r.more with
    | Types.Tvariant row' -> let fs, c = go row' in r.fields @ fs, c
    | _ -> r.fields, r.closed in
  let fields, closed = go row in
  ignore closed;
  let ok = List.for_all (fun (_, f) -> match Types.row_field_repr f with
    | Types.Rpresent None | Types.Rabsent | Types.Reither (true, [], _) -> true
    | _ -> false) fields in
  if not ok then None else
  Some (List.sort_uniq compare (List.filter_map (fun (l, f) -> match Types.row_field_repr f with
    | Types.Rabsent -> None | _ -> Some ("`" ^ l)) fields))
(* A variant type (any parameters) with at least one constructor with arguments, none of
   them GADT-style (`cd_res`), unboxed or extensible: an algebraic data type. *)
let adt p =
  if Path.same p Predef.path_unit || Path.same p Predef.path_bool || Path.same p Predef.path_list
     || Path.same p Predef.path_option then false else
  match (try Env.find_type p !cur_env with Not_found -> Env.find_type p !tenv) with
  | { Types.type_kind = Types.Type_variant (cs, Types.Variant_regular); _ } ->
      List.exists (fun (c : Types.constructor_declaration) -> c.cd_args <> Types.Cstr_tuple []) cs
      && List.for_all (fun (c : Types.constructor_declaration) -> c.cd_res = None) cs
  | _ -> false
  | exception Not_found -> false
(* A record type with at least one mutable field, regular (boxed) representation (heap
   slice): its number of fields. Its fields are not expanded (such types are recursive:
   Doubly_linked's element points to elements). Stdlib's ['a ref] is one (one field). *)
let mrecord p =
  match (try Env.find_type p !cur_env with Not_found -> Env.find_type p !tenv) with
  | { Types.type_kind = Types.Type_record (ls, Types.Record_regular); _ }
    when List.exists (fun (l : Types.label_declaration) -> l.ld_mutable = Asttypes.Mutable) ls ->
      Some (List.length ls)
  | _ -> None
  | exception Not_found -> None
let poly_tags row =
  let rec closed row =
    let Types.Row r = Types.row_repr row in
    match Types.get_desc r.more with
    | Types.Tvariant row' -> closed row'
    | _ -> r.closed in
  if closed row then poly_tags_any row else None
(* Attributes that have no effect on the meaning of a program in stock OCaml
   5.5.1 (optimisation and allocation-checker hints): accepted on any placement
   with an empty payload or one bare identifier from the list. Every other
   attribute (warning controls, docs, ppx leftovers, unknown names) is recorded
   and rejected by the translator; a neutral one is neither recorded nor
   censused. *)
let neutral_names = ["inline";"ocaml.inline";"inlined";"ocaml.inlined";"cold";"ocaml.cold";
  "zero_alloc";"specialise";"ocaml.specialise";"specialised";"ocaml.specialised";"local";"ocaml.local"]
let neutral_args = ["never";"always";"strict";"opt"]
let neutral_attribute (a : Parsetree.attribute) =
  List.mem a.attr_name.txt neutral_names &&
  (match a.attr_payload with
   | Parsetree.PStr [] -> true
   | Parsetree.PStr [{pstr_desc = Pstr_eval ({pexp_desc = Pexp_ident {txt = Longident.Lident x; _};
                                              pexp_attributes = []; _}, []); _}] -> List.mem x neutral_args
   | _ -> false)
(* Library mode (--lib): how an identifier resolves across units, and the
   immediate64 type rule; set by [Lib] below, unused (null) otherwise. *)
let lib_mode = ref false
(* Library mode, --opaque UNIT.UID: an application whose head resolves to a
   designated never-returning function is translated as a raise; its arguments
   are not translated, so they are not censused either (both trees; the
   Parsetree application is matched by the head's location). *)
let opaque_app : (Typedtree.expression -> bool) ref = ref (fun _ -> false)
let opaque_papp : (Parsetree.expression -> bool) ref = ref (fun _ -> false)
let ident_target : (Typedtree.expression -> Path.t -> Longident.t Location.loc -> string) ref =
  ref (fun _ _ _ -> "null")
let abstract_rule : (Types.type_expr -> Types.type_expr option) ref = ref (fun _ -> None)

(* ---- Library mode (--lib): translate from the .cmt files a build (dune) wrote.
   Identifiers resolve by the compiler's own shapes (Env.shape_of_path,
   Shape_reduce over the units' cmt_impl_shape), never by spelling. One generic
   rule beyond the compiler's reduction: the 64-bit instance of
   Stdlib.Sys.Immediate64. A unit that includes the unpacking of a value
   [impl : (module S)] defined as [match repr with Immediate -> (module I : S) |
   Non_immediate -> (module E : S)], where [repr] is
   Stdlib.Sys.Immediate64.Make(I')(E').repr, is read as [include I] on the
   pinned target (amd64, word_size 64: sys.ml takes [magic Immediate]); its
   [t] (Make(I')(E').t, abstract) is read as I'.t. The rule fires only on that
   exact shape and fails closed otherwise. ---- *)
module Lib = struct
  (* dirs: ROOT=OBJDIR pairs, a dune build root and an object directory under it
     (cmt load paths are relative to their own build's root). *)
  let dirs : (string * string) list ref = ref []
  let root = ref ""
  let cmts : (string, Cmt_format.cmt_infos option) Hashtbl.t = Hashtbl.create 64
  let find_cmt u =
    List.find_map (fun (r, d) ->
      let f = Filename.concat d (String.uncapitalize_ascii u ^ ".cmt") in
      if Sys.file_exists f then Some (r, f) else None) !dirs
  let roots : (string, string) Hashtbl.t = Hashtbl.create 64
  let load u = match Hashtbl.find_opt cmts u with
    | Some c -> c
    | None ->
      let c = Option.map (fun (r, f) -> Hashtbl.replace roots u r; Cmt_format.read_cmt f) (find_cmt u) in
      Hashtbl.add cmts u c; c
  let init_lp ?(r = !root) (cmt : Cmt_format.cmt_infos) =
    let lp = cmt.cmt_loadpath in
    let abs d = if Filename.is_relative d then Filename.concat r d else d in
    Load_path.init ~auto_include:Load_path.no_auto_include
      ~visible:(r :: List.map abs lp.Load_path.visible) ~hidden:(List.map abs lp.Load_path.hidden)
  let rec strip m = match m.mod_desc with
    | Tmod_structure s -> Some s
    | Tmod_constraint (m,_,_,_) -> strip m
    | _ -> None
  let path_is p s = Path.name p = s
  (* Immediate64 units: unit name -> (value name -> shape of the Immediate
     implementation's item, the immediate type path I'.t). *)
  let imm64 : (string, (string -> Shape.t) * Path.t) Hashtbl.t = Hashtbl.create 4
  let imm64_err = ref []
  let imm64_int : (string, bool) Hashtbl.t = Hashtbl.create 4
  let ident_of_expr e = match e.exp_desc with Texp_ident (p,_,_) -> Some p | _ -> None
  let analyse_unit u (cmt : Cmt_format.cmt_infos) =
    match cmt.cmt_annots with
    | Implementation st ->
      (* the include of (val X.impl : S) *)
      let unpacked = List.filter_map (fun i -> match i.str_desc with
        | Tstr_include {incl_mod; _} ->
            let rec unp m = match m.mod_desc with
              | Tmod_unpack (e,_) -> ident_of_expr e
              | Tmod_constraint (m,_,_,_) -> unp m
              | _ -> None in
            unp incl_mod
        | _ -> None) st.str_items in
      (match unpacked with
       | [] -> ()
       | [Path.Pdot (Path.Pident mid, vname)] ->
         let fail why = imm64_err := (u ^ ": " ^ why) :: !imm64_err in
         (* the module mid, its binding vname *)
         let md = List.find_map (fun i -> match i.str_desc with
           | Tstr_module {mb_id = Some id; mb_expr; _} when Ident.same id mid -> strip mb_expr
           | _ -> None) st.str_items in
         (match md with
          | None -> fail "unpacked module is not a structure"
          | Some md ->
            let vb = List.find_map (fun i -> match i.str_desc with
              | Tstr_value (_, vbs) -> List.find_opt (fun vb -> match vb.vb_pat.pat_desc with
                  | Tpat_var (id,_,_) -> Ident.name id = vname | _ -> false) vbs
              | _ -> None) (List.rev md.str_items) in
            (match vb with
             | Some {vb_expr = {exp_desc = Texp_match (scr, cases, [], Total); _}; _} ->
               let senv = Envaux.env_of_only_summary scr.exp_env in
               let scr_ok = match ident_of_expr scr with
                 | Some p -> (match Types.get_desc (Ctype.expand_head senv scr.exp_type) with
                     | Types.Tconstr (tp, [_], _) ->
                         (* repr : t repr, where t repr is Stdlib__Sys.Immediate64.Make(I)(E).repr *)
                         ignore p; (match tp with
                           | Path.Pdot (Path.Papply (Path.Papply (mk, i'), _), "repr")
                             when path_is mk "Stdlib__Sys.Immediate64.Make" -> Some i'
                           | _ -> None)
                     | _ -> None)
                 | None -> None in
               let case_of c = match c.c_lhs.pat_desc, c.c_guard with
                 | Tpat_value v, None -> (match (v :> pattern).pat_desc with
                     | Tpat_construct (_, cd, [], None) -> Some (cd.cstr_name, cd, c.c_rhs)
                     | _ -> None)
                 | _ -> None in
               let cs = List.map case_of cases in
               (match scr_ok, cs with
                | Some i', [Some ("Immediate", cd, rhs); Some ("Non_immediate", cd', _)]
                  (* the constructors are Stdlib's: the type they build is the
                     scrutinee's (Make(I)(E).repr, checked above) *)
                  when (match Types.get_desc (Ctype.expand_head senv cd.Data_types.cstr_res),
                              Types.get_desc (Ctype.expand_head senv cd'.Data_types.cstr_res),
                              Types.get_desc (Ctype.expand_head senv scr.exp_type) with
                        | Types.Tconstr (p,_,_), Types.Tconstr (p',_,_), Types.Tconstr (q,_,_) ->
                            Path.same p q && Path.same p' q
                        | _ -> false) ->
                  (match rhs.exp_desc with
                   | Texp_pack m ->
                     let rec imod m = match m.mod_desc with
                       | Tmod_ident (p,_) -> Some (p, m.mod_env)
                       | Tmod_constraint (m,_,_,_) -> imod m
                       | _ -> None in
                     (match imod m with
                      | Some (Path.Pident nid, _) ->
                        (* the Immediate implementation: a structure bound earlier in
                           the same module, by compiler identity *)
                        let nm = List.find_map (fun i -> match i.str_desc with
                          | Tstr_module {mb_id = Some id; mb_expr; _} when Ident.same id nid -> strip mb_expr
                          | _ -> None) md.str_items in
                        (match nm with
                         | None -> fail "immediate implementation is not a local structure"
                         | Some nm ->
                           let rec find n = function
                             | [] -> None
                             | i :: rest -> (match i.str_desc with
                               | Tstr_value (_, vbs) ->
                                 (match List.find_opt (fun vb -> match vb.vb_pat.pat_desc with Tpat_var (id,_,_) -> Ident.name id = n | _ -> false) vbs with
                                  | Some {vb_pat = {pat_desc = Tpat_var (_,_,uid); _}; _} -> Some (Shape.leaf uid)
                                  | _ -> find n rest)
                               | Tstr_primitive vd when vd.val_name.txt = n -> Some (Shape.leaf vd.val_val.val_uid)
                               | Tstr_include {incl_mod; incl_type; _}
                                 when List.exists (function Types.Sig_value (id,_,_) -> Ident.name id = n | _ -> false) incl_type ->
                                 (match imod incl_mod with
                                  | Some (p, env) ->
                                    (* a module of this unit (a local identifier) is
                                       projected from the unit's own shape; any other
                                       path by the compiler's shape of the path *)
                                    let base = match p with
                                      | Path.Pident id when not (Ident.global id) ->
                                          Shape.proj (Shape.for_persistent_unit u) (Ident.name id, Shape.Sig_component_kind.Module)
                                      | _ ->
                                          let env = Envaux.env_of_only_summary env in
                                          Env.shape_of_path ~namespace:Shape.Sig_component_kind.Module env p in
                                    Some (Shape.proj base (n, Shape.Sig_component_kind.Value))
                                  | None -> None)
                               | _ -> find n rest) in
                           let lookup n = match find n (List.rev nm.str_items) with
                             | Some sh -> sh
                             | None -> Shape.leaf_for_unpack () in
                           Hashtbl.replace imm64 u (lookup, Path.Pdot (i', "t"));
                           let ity = try Ctype.expand_head senv (Ctype.newconstr (Path.Pdot (i', "t")) []) with _ -> Predef.type_unit in
                           Hashtbl.replace imm64_int u (match Types.get_desc ity with
                             | Types.Tconstr (q, [], _) -> Path.same q Predef.path_int
                             | _ -> false))
                      | _ -> fail "Immediate case is not a module identifier")
                   | _ -> fail "Immediate case is not a packed module")
                | _ -> fail "impl is not a match on Stdlib.Sys.Immediate64 repr")
             | _ -> fail "unpacked value is not a total match"))
       | _ -> imm64_err := (u ^ ": include of an unpacked module outside the Immediate64 rule") :: !imm64_err)
    | _ -> ()
  let rec packs acc (t : Shape.t) = match t.desc with
    | Shape.Pack id -> id :: acc
    | Shape.Struct m -> Shape.Item.Map.fold (fun _ t acc -> packs acc t) m acc
    | Shape.Proj (t, _) | Shape.Alias t | Shape.Abs (_, t) -> packs acc t
    | Shape.App (a, b) -> packs (packs acc a) b
    | _ -> acc
  let rec rewrite u (t : Shape.t) : Shape.t = match t.desc with
    | Shape.Struct m -> Shape.str ?uid:t.uid (Shape.Item.Map.map (rewrite u) m)
    | Shape.Proj ({desc = Shape.Pack _; _}, it) when Shape.Item.kind it = Shape.Sig_component_kind.Value ->
        (match Hashtbl.find_opt imm64 u with Some (f,_) -> f (Shape.Item.name it) | None -> t)
    | _ -> t
  let imports : string list ref = ref []
  let analysed = Hashtbl.create 16
  let unit_shape u = match load u with
    | Some c ->
      if not (Hashtbl.mem analysed u) then begin
        Hashtbl.add analysed u ();
        let saved = Load_path.get_paths () in
        init_lp ~r:(Option.value ~default:!root (Hashtbl.find_opt roots u)) c; (try analyse_unit u c with e -> imm64_err := (u ^ ": " ^ Printexc.to_string e) :: !imm64_err);
        Load_path.init ~auto_include:Load_path.no_auto_include ~visible:saved.visible ~hidden:saved.hidden
      end;
      Option.map (rewrite u) c.cmt_impl_shape
    | None -> None
  module R = Shape_reduce.Make (struct let fuel = 50 let read_unit_shape ~unit_name = unit_shape unit_name end)
  (* A partially reduced occurrence that stopped at a packed module: the unit whose
     implementation shape holds that Pack (searched among the imported units; Ident
     stamps are per unit, so a Pack must be found in exactly one, else unresolved). *)
  let pack_owner id =
    let owners = List.filter (fun u -> match load u with
      | Some c -> (match c.cmt_impl_shape with
          | Some sh -> List.exists (Ident.same id) (packs [] sh)
          | None -> false)
      | None -> false) !imports in
    match owners with [u] -> ignore (unit_shape u); Some u | _ -> None
  let rec rewrite_packs (t : Shape.t) : Shape.t = match t.desc with
    | Shape.Proj ({desc = Shape.Pack id; _}, _) ->
        (match pack_owner id with Some u -> rewrite u t | None -> t)
    | Shape.Proj (a, it) -> Shape.proj ?uid:t.uid (rewrite_packs a) it
    | Shape.Alias a -> Shape.alias ?uid:t.uid (rewrite_packs a)
    | _ -> t
  (* The declaration a uid names: a binding of the unit (translatable) or an
     external (a primitive); anything else is opaque. *)
  (* The compiler's own resolution of each identifier occurrence
     (cmt_ident_occurrences, -bin-annot-occurrences), keyed by source location;
     a result that needs other units is finished here with their shapes. An
     occurrence location shared by different results (ppx output) is ambiguous. *)
  let occ : (int * int * string * string, Shape_reduce.result option) Hashtbl.t = Hashtbl.create 256
  let key (lid : Longident.t Location.loc) =
    let l = lid.loc in
    (l.loc_start.pos_cnum, l.loc_end.pos_cnum, l.loc_start.pos_fname, String.concat "." (Longident.flatten lid.txt))
  let load_occurrences (cmt : Cmt_format.cmt_infos) =
    imports := List.map fst cmt.cmt_imports;
    List.iter (fun ((lid : Longident.t Location.loc), r) ->
      let k = key lid in
      match Hashtbl.find_opt occ k with
      | None -> Hashtbl.replace occ k (Some r)
      | Some (Some r') when r' == r -> ()
      | Some _ -> Hashtbl.replace occ k None) cmt.cmt_ident_occurrences
  let opaque : string list ref = ref []
  let current_unit = ref ""
  let memo = Hashtbl.create 256
  let rec target_json _e _p lid = match target_uid lid with
    | Some _ | None -> target_json' lid
  and target_uid lid =
    match resolve lid with
    | Some (Shape.Uid.Item {comp_unit; id; _}) -> Some (comp_unit, id)
    | _ -> None
  and resolve lid =
    let r = resolved lid in
    let rec uid_of = function
      | Shape_reduce.Resolved uid -> Some uid
      | Resolved_alias (_, r) -> uid_of r
      | _ -> None in
    uid_of r
  and resolved (lid : Longident.t Location.loc) =
    match Hashtbl.find_opt memo (key lid) with Some r -> r | None ->
    let r = resolved' lid in Hashtbl.replace memo (key lid) r; r
  and resolved' (lid : Longident.t Location.loc) =
    let r = match Hashtbl.find_opt occ (key lid) with
      | Some (Some r) -> r
      | Some None -> Shape_reduce.Internal_error_missing_uid
      | None -> Shape_reduce.Internal_error_missing_uid in
    (* An item the current unit includes from an unpacked module, used inside
       that unit (a local opaque uid): its Immediate64 rule names the item, by
       the occurrence's last component (an unqualified identifier only). *)
    let r = match r, lid.txt with
      | Shape_reduce.Resolved_local_use (Shape.Uid.Local_opaque_item {comp_unit; _}), Longident.Lident x
        when comp_unit = !current_unit ->
          ignore (unit_shape comp_unit);
          (match Hashtbl.find_opt imm64 comp_unit with
           | Some (f, _) -> Shape_reduce.Unresolved (f x)
           | None -> r)
      | _ -> r in
    let r = match r with
      | Shape_reduce.Unresolved sh | Shape_reduce.Missing_uid sh ->
        (* reduce with the other units' shapes; a result stopped at a packed module
           is rewritten by its unit's Immediate64 rule and reduced again (bounded) *)
        let rec go n sh =
          match (try R.reduce_for_uid Env.empty sh with _ -> Shape_reduce.Internal_error_missing_uid) with
          | (Shape_reduce.Unresolved sh' | Shape_reduce.Missing_uid sh') as r when n > 0 ->
              let sh'' = rewrite_packs sh' in if sh'' == sh' then r else go (n - 1) sh''
          | r -> r in
        go 4 sh
      | r -> r in
    r
  and target_json' lid =
    let r = resolved lid in
    let rec uid_of = function
      | Shape_reduce.Resolved uid -> Some uid
      | Resolved_alias (_, r) -> uid_of r
      | _ -> None in
    match uid_of r with
    | Some (Shape.Uid.Item {comp_unit; id; _} as uid) ->
      let decl = match load comp_unit with
        | Some c -> Shape.Uid.Tbl.find_opt c.cmt_uid_to_decl uid
        | None -> None in
      let base = ["unit", s comp_unit; "uid", string_of_int id] in
      (match decl with
       | Some (Value vd) -> (match vd.val_val.val_kind with
           | Types.Val_prim pr -> obj (base @ ["kind", s "primitive"; "prim", s pr.Primitive.prim_name;
                                               "arity", string_of_int pr.prim_arity])
           | _ -> obj (base @ ["kind", s "value_decl"]))
       | Some (Value_binding vb) -> obj (base @ ["kind", s "binding"; "line", string_of_int vb.vb_loc.loc_start.pos_lnum])
       | Some _ -> obj (base @ ["kind", s "other"])
       | None -> obj (base @ ["kind", s "unknown"]))
    | Some (Shape.Uid.Predef n) -> obj ["kind", s "predef"; "name", s n]
    | _ -> (match r with
        | Shape_reduce.Unresolved {desc = Shape.Proj ({desc = Shape.Comp_unit "Stdlib"; _}, it); _} ->
            (* Stdlib's own shape is reachable (stdlib.cmt); reduce it for its declaration *)
            obj ["kind", s "stdlib"; "name", s (Shape.Item.name it)]
        | _ -> obj ["kind", s "unresolved"; "why", s (Format.asprintf "%a" Shape_reduce.print_result r)])
  (* The immediate64 type rule: an abstract Make(I)(E).t of a unit with the
     Immediate64 shape reads as I.t; this is the only abstract type expanded. *)
  (* A private abbreviation (type t = private u) has the representation of u;
     library mode reads it as u only when u is (after expansion) int, through
     the Immediate64 rule or directly. *)
  let rec abstract t = match Types.get_desc t with
    | Types.Tconstr (_, [], _) when (match Types.get_desc (try Ctype.expand_head_opt !tenv t with _ -> t) with
        | Types.Tconstr (q, [], _) -> not (Path.same q (match Types.get_desc t with Types.Tconstr (p,_,_) -> p | _ -> q))
        | _ -> false)
        && (match Types.get_desc (try Ctype.expand_head !tenv t with _ -> t) with
            | Types.Tconstr (q, [], _) -> (match Types.get_desc t with Types.Tconstr (p,_,_) -> Path.same p q | _ -> false)
            | _ -> false) ->
      (* t is a private abbreviation that expand_head keeps: look through it *)
      let u = try Ctype.expand_head_opt !tenv t with _ -> t in
      (match Types.get_desc u with
       | Types.Tconstr (q, [], _) when Path.same q Predef.path_int -> Some u
       | _ -> (match abstract u with
           | Some v when (match Types.get_desc v with Types.Tconstr (q,[],_) -> Path.same q Predef.path_int | _ -> false) -> Some v
           | _ -> None))
    | Types.Tconstr (Path.Pdot (Path.Papply (Path.Papply (mk, i), _), "t"), [], _)
      when Path.name mk = "Stdlib__Sys.Immediate64.Make" ->
      (* Make(I)(E).t itself (inside the unit that applies it): I.t, on the
         64-bit target, when I.t is int; the functor's own sys.ml body is the
         evidence (repr = magic Immediate when word_size = 64) *)
      let ity = try Ctype.expand_head !tenv (Ctype.newconstr (Path.Pdot (i, "t")) []) with _ -> Predef.type_unit in
      (match Types.get_desc ity with
       | Types.Tconstr (q, [], _) when Path.same q Predef.path_int -> Some Predef.type_int
       | _ -> None)
    | Types.Tconstr (p, [], _) ->
      (* p is the abstract t of a unit U = Make_immediate64-style include; its
         declaration (found in the current environment) has no manifest *)
      let head = Ident.name (phead p) in
      (match p with
       | Path.Pdot (Path.Pident _, "t") ->
         ignore (unit_shape head);
         (match Hashtbl.find_opt imm64 head with
          | Some (_, it) ->
            (* the immediate argument's t must expand to the predefined int in
               U's own environment *)
            (match Hashtbl.find_opt imm64_int head with
             | Some true -> Some Predef.type_int
             | _ -> None)
          | None -> None)
       | _ -> None)
    | _ -> None
end
let rec ty t =
  let t = expand t in
  let t = match !abstract_rule t with Some t -> t | None -> t in
  match Types.get_desc t with
  | Types.Tconstr (p,_,_) when mrecord p <> None ->
      arr [s "mrecord"; s (Path.name p); string_of_int (Option.get (mrecord p))]
  | Types.Tconstr (p,_,_) when adt p -> arr [s "adt"; s (Path.name p)]
  | Types.Tconstr (p,_,_) when record p <> None ->
      arr (s "record" :: s (Path.name p) :: List.map (fun (n,t) -> arr [s n; ty t]) (Option.get (record p)))
  | Types.Tconstr (p,[a],_) when Path.same p Predef.path_array -> arr [s "array"; ty a]
  | Types.Tconstr (p,[a],_) when Path.same p Predef.path_iarray -> arr [s "iarray"; ty a]
  | Types.Tconstr (p,[],_) when enum p <> None ->
      arr (s "enum" :: s (Path.name p) :: List.map s (Option.get (enum p)))
  | Types.Tconstr (p,ts,_) -> arr (s (Path.name p) :: List.map ty ts)
  | Types.Ttuple ts -> arr (s "tuple" :: List.map (fun (l,t) -> if l <> None then s "labelled" else ty t) ts)
  | Types.Tarrow (l,a,b,_) -> arr [s "arrow";ty a;ty b;s (label l)]
  | Types.Tvariant row when poly_tags row <> None ->
      arr (s "enum" :: s "`poly" :: List.map s (Option.get (poly_tags row)))
  (* An open row of constant tags ([> `Merged | `Same_already ], an unannotated result):
     its present tags; only the heap slice accepts it (as an enum of unknown extent). *)
  | Types.Tvariant row when poly_tags_any row <> None ->
      arr (s "openpoly" :: s "`poly" :: List.map s (Option.get (poly_tags_any row)))
  (* A row with a tag carrying an argument (strings slice: Base's `char of char |
     `char_list of char list): typed `.any` by the translator, tags with their argument. *)
  | Types.Tvariant _ -> arr [s "polyvariant"]
  | Types.Tvar _ | Types.Tunivar _ -> arr [s "variable"; string_of_int (Types.get_id t)]
  | Types.Tpoly (t,[]) -> ty t
  | Types.Tlink t | Types.Tsubst (t,_) -> ty t
  | _ -> arr [s "other"]
let constant = function
  | Asttypes.Const_int n -> node "Const_int" ["v",s (string_of_int n)]
  | Asttypes.Const_string (x,_,_) -> node "Const_string" ["v",s x]
  | Asttypes.Const_char c -> node "Const_char" ["v",s (string_of_int (Char.code c))]
  | Asttypes.Const_float _ -> node "Const_float" []
  (* The compiler's own value of the literal (signed decimal), read by --intconv only. *)
  | Asttypes.Const_int32 n -> node "Const_int32" ["v",s (Int32.to_string n)]
  | Asttypes.Const_int64 n -> node "Const_int64" ["v",s (Int64.to_string n)]
  | Asttypes.Const_nativeint n -> node "Const_nativeint" ["v",s (Nativeint.to_string n)]
let pextra = function
  | Tpat_constraint _ -> s "Tpat_constraint"
  | Tpat_type _ -> s "Tpat_type"
  | Tpat_open _ -> s "Tpat_open"
  | Tpat_unpack _ -> s "Tpat_unpack"
let eextra = function
  | Texp_constraint _ -> s "Texp_constraint"
  | Texp_coerce _ -> s "Texp_coerce"
  | Texp_poly _ -> s "Texp_poly"
  | Texp_newtype _ -> s "Texp_newtype"
let ctor cd = ["name",s cd.Data_types.cstr_name; "type",ty cd.Data_types.cstr_res;
  "constant",flag (cd.Data_types.cstr_arity = 0);
  (* An inline record argument: its number of fields (else -1). *)
  "inline",(match cd.Data_types.cstr_inlined with
    | Some { Types.type_kind = Types.Type_record (ls, _); _ }
      when List.for_all (fun (l : Types.label_declaration) -> l.ld_mutable = Asttypes.Immutable) ls ->
        string_of_int (List.length ls)
    | Some _ -> "-2" | None -> "-1");
  "arity",string_of_int cd.Data_types.cstr_arity;
  "path",s (match cd.Data_types.cstr_tag with Data_types.Cstr_extension (p,_) -> Path.name p | _ -> "")]
let rec pat : type k. k general_pattern -> string = fun p ->
  cur_env := (try Envaux.env_of_only_summary p.pat_env with _ -> Env.empty);
  let common = ["type",ty p.pat_type;"extra",arr (List.map (fun (x,_,_) -> pextra x) p.pat_extra)] in
  let n k xs = node k (xs @ common) in
  match p.pat_desc with
  | Tpat_any -> n "Tpat_any" []
  | Tpat_var (i,_,_) -> n "Tpat_var" ["id",id i]
  | Tpat_alias (p,i,_,_,_) -> n "Tpat_alias" ["pat",pat p;"id",id i]
  | Tpat_constant c -> n "Tpat_constant" ["c",constant c]
  | Tpat_tuple ps -> n "Tpat_tuple" ["args",arr (List.map (fun (l,p) -> if l <> None then node "labelled tuple" [] else pat p) ps)]
  | Tpat_construct (_,cd,ps,extra) -> n "Tpat_construct" (ctor cd @ ["args",arr (List.map pat ps);"existential",flag (extra <> None)])
  | Tpat_variant (l,None,_) -> n "Tpat_variant" ["tag",s ("`" ^ l)]
  | Tpat_variant (l,Some a,_) -> n "Tpat_variant" ["tag",s ("`" ^ l);"arg",pat a]
  | Tpat_record (fs,cl) -> n "Tpat_record" ["closed",flag (cl = Asttypes.Closed);
      "fields",arr (List.map (fun (_,(l : Data_types.label_description),p) ->
        obj ["name",s l.lbl_name;"pos",string_of_int l.lbl_pos;"n",string_of_int (Array.length l.lbl_all);"pat",pat p]) fs)]
  | Tpat_array _ -> n "Tpat_array" []
  | Tpat_lazy _ -> n "Tpat_lazy" []
  | Tpat_value p -> pat (p :> pattern)
  | Tpat_exception p -> n "Tpat_exception" ["pat",pat p]
  | Tpat_or (a,b,_) -> n "Tpat_or" ["args",arr [pat a; pat b]]
let rec expr e =
  cur_env := (try Envaux.env_of_only_summary e.exp_env with _ -> Env.empty);
  let n k xs = node k (xs @ ["type",ty e.exp_type;"extra",arr (List.map (fun (x,_,_) -> eextra x) e.exp_extra)]) in
  match e.exp_desc with
  | Texp_ident (p,lid,vd) -> n "Texp_ident" ["prim",(match vd.Types.val_kind with
        | Types.Val_prim pr -> s pr.Primitive.prim_name | _ -> "null");"target",!ident_target e p lid;
      "path",s (Path.name p);"id",(match p with Path.Pident i -> id i | _ -> "null");
      "head",id (Path.head p);"headname",s (Ident.name (Path.head p));"global",flag (Ident.global (Path.head p))]
  | Texp_constant c -> n "Texp_constant" ["c",constant c]
  | Texp_let (rf,vbs,b) -> n "Texp_let" ["rec",flag (rf = Asttypes.Recursive);"bindings",arr (List.map vb vbs);"body",expr b]
  | Texp_function (ps,b) ->
      let param p = obj ["label",flag (match p.fp_arg_label with Asttypes.Optional _ -> true | _ -> false);
        "lname",s (label p.fp_arg_label);"partial",flag (p.fp_partial = Partial);
        "newtypes",flag (p.fp_newtypes <> []);"param",id p.fp_param;
        "pat",(match p.fp_kind with Tparam_pat p -> pat p | Tparam_optional_default (p,_) -> pat p);
        "default",(match p.fp_kind with Tparam_pat _ -> "null" | Tparam_optional_default (_,d) -> expr d)] in
      let body = match b with
        | Tfunction_body e -> obj ["expr",expr e]
        | Tfunction_cases c -> obj ["param",id c.param;"partial",flag (c.partial = Partial);"cases",arr (List.map case c.cases);
            "extra",(match c.exp_extra with None -> "null" | Some x -> eextra x)] in
      n "Texp_function" ["params",arr (List.map param ps);"body",body]
  | Texp_apply (f,args) -> n "Texp_apply" ["head",expr f;"args",arr (List.map (fun (l,a) ->
      match l, a with
      | _, Arg e -> expr e | _, Omitted () -> node "Omitted" []) args);
      "labels",arr (List.map (fun (l,_) -> s (label l)) args)]
  | Texp_match (a,cs,eff,partial) -> n "Texp_match" ["scrutinee",expr a;"cases",arr (List.map case cs);"effects",flag (eff <> []);"partial",flag (partial = Partial)]
  | Texp_try (a,cs,eff) -> n "Texp_try" ["scrutinee",expr a;"cases",arr (List.map case cs);"effects",flag (eff <> [])]
  | Texp_tuple es -> n "Texp_tuple" ["args",arr (List.map (fun (l,e) -> if l <> None then node "labelled tuple" [] else expr e) es)]
  | Texp_construct (_,cd,es) -> n "Texp_construct" (ctor cd @ ["args",arr (List.map expr es)])
  | Texp_ifthenelse (c,a,b) -> n "Texp_ifthenelse" ["cond",expr c;"yes",expr a;"no",(match b with None -> "null" | Some e -> expr e)]
  | Texp_sequence (a,b) -> n "Texp_sequence" ["a",expr a;"b",expr b]
  | Texp_variant (l,None) -> n "Texp_variant" ["tag",s ("`" ^ l)]
  | Texp_variant (l,Some a) -> n "Texp_variant" ["tag",s ("`" ^ l);"arg",expr a]
  | Texp_record {fields; extended_expression; _} -> n "Texp_record" ["extended",flag (extended_expression <> None);
      "fields",arr (Array.to_list (Array.map (fun ((l : Data_types.label_description),d) ->
        obj ["name",s l.lbl_name;"pos",string_of_int l.lbl_pos;"def",(match d with Overridden (_,e) -> expr e | Kept _ -> "null")]) fields))]
  | Texp_atomic_loc _ -> n "Texp_atomic_loc" []
  | Texp_field (r,_,l) -> n "Texp_field" ["record",expr r;"pos",string_of_int l.lbl_pos;
      "n",string_of_int (Array.length l.lbl_all);"mutable",flag (l.lbl_mut = Asttypes.Mutable);
      "regular",flag (match l.lbl_repres with Types.Record_regular -> true | _ -> false)]
  | Texp_setfield (r,_,l,v) -> n "Texp_setfield" ["record",expr r;"pos",string_of_int l.lbl_pos;
      "n",string_of_int (Array.length l.lbl_all);"mutable",flag (l.lbl_mut = Asttypes.Mutable);
      "regular",flag (match l.lbl_repres with Types.Record_regular -> true | _ -> false);"value",expr v]
  | Texp_array (m,es) -> n "Texp_array" ["mutable",flag (m = Asttypes.Mutable);"args",arr (List.map expr es)]
  | Texp_while (c,b) -> n "Texp_while" ["cond",expr c;"body",expr b]
  | Texp_for (i,p,lo,hi,dir,b) -> n "Texp_for" ["id",id i;
      "anon",flag (match p.Parsetree.ppat_desc with Parsetree.Ppat_any -> true | _ -> false);
      "lo",expr lo;"hi",expr hi;"up",flag (dir = Asttypes.Upto);"body",expr b]
  | Texp_send _ -> n "Texp_send" []
  | Texp_new _ -> n "Texp_new" []
  | Texp_instvar _ -> n "Texp_instvar" []
  | Texp_setinstvar _ -> n "Texp_setinstvar" []
  | Texp_override _ -> n "Texp_override" []
  | Texp_assert (c,l) -> n "Texp_assert" ["cond",expr c;"file",s l.Location.loc_start.pos_fname;
      "line",string_of_int l.loc_start.pos_lnum;"col",string_of_int (l.loc_start.pos_cnum - l.loc_start.pos_bol)]
  | Texp_lazy _ -> n "Texp_lazy" []
  | Texp_object _ -> n "Texp_object" []
  | Texp_pack _ -> n "Texp_pack" []
  | Texp_letop _ -> n "Texp_letop" []
  | Texp_unreachable -> n "Texp_unreachable" []
  | Texp_extension_constructor _ -> n "Texp_extension_constructor" []
  | Texp_struct_item ({str_desc = Tstr_open {open_expr = {mod_desc = Tmod_ident (p,_); _}; open_override; _}; _},b) ->
      n "Texp_struct_item" ["open",s (Path.name p);"override",flag (open_override = Asttypes.Override);"body",expr b]
  (* --intconv: `let module L = M in e` (Base's `let module L = Hex_lexer in`): a local alias of
     a module path. *)
  | Texp_struct_item ({str_desc = Tstr_module {mb_id = Some l; mb_attributes = []; mb_expr = {mod_desc = Tmod_ident (p,_); mod_attributes = []; _}; _}; _},b) ->
      n "Texp_struct_item" ["open","null";"letmodule",id l;"path",s (Path.name p);"head",id (Path.head p);
        "global",flag (Ident.global (Path.head p));"body",expr b]
  | Texp_struct_item _ -> n "Texp_struct_item" ["open","null"]
and case : type k. k case -> string = fun c -> obj ["pat",pat c.c_lhs;"guard",(match c.c_guard with None -> "null" | Some e -> expr e);"body",expr c.c_rhs;"continuation",flag (c.c_cont <> None)]
and vb v = obj ["pat",pat v.vb_pat;"expr",expr v.vb_expr;
  (* [@tail_mod_cons] (strings slice): the TMC transformation changes evaluation order. *)
  "tmc",flag (List.exists (fun (a : Parsetree.attribute) -> a.attr_name.txt = "tail_mod_cons") v.vb_attributes);
  "uid",(match v.vb_pat.pat_desc with Tpat_var (_,_,u) -> (match u with Shape.Uid.Item {id;_} -> string_of_int id | _ -> "null") | _ -> "null");
  "line",string_of_int v.vb_loc.loc_start.pos_lnum]
let rec item i = match i.str_desc with
  | Tstr_value (rf,vbs) -> node "Tstr_value" ["rec",flag (rf = Asttypes.Recursive);"bindings",arr (List.map vb vbs)]
  | Tstr_exception e -> let c = e.tyexn_constructor in
      node "Tstr_exception" ["name",s c.ext_name.txt;"args",(match c.ext_kind with
        | Text_decl (_,Cstr_tuple ts,None) -> arr (List.map (fun t -> ty t.ctyp_type) ts)
        | _ -> "null")]
  | Tstr_eval _ -> node "Tstr_eval" []
  | Tstr_primitive vd -> node "Tstr_primitive" ["name",s vd.val_name.txt;"id",id vd.val_id;
      "prims",arr (List.map s vd.val_prim);"type",ty vd.val_val.Types.val_type]
  | Tstr_type (_,ds) -> node "Tstr_type" ["decls",arr (List.map (fun d -> obj ["name",s d.typ_name.txt;
      "params",string_of_int (List.length d.typ_params);
      "manifest",(match d.typ_manifest with None -> "null" | Some t -> ty t.ctyp_type);
      "ctors",(match d.typ_kind with
        | Ttype_variant cs -> arr (List.map (fun c -> obj ["name",s c.cd_name.txt;
            "constant",flag (c.cd_args = Cstr_tuple [] && c.cd_res = None);
            "gadt",flag (c.cd_res <> None);
            "inline",flag (match c.cd_args with Cstr_record _ -> true | _ -> false);
            "mutable",flag (match c.cd_args with Cstr_record ls -> List.exists (fun l -> l.ld_mutable <> Asttypes.Immutable) ls | _ -> false)]) cs)
        | Ttype_abstract -> "null"
        | Ttype_record ls when List.for_all (fun l -> l.ld_mutable = Asttypes.Immutable) ls -> s "record"
        | Ttype_record _ -> s "mrecord"
        | _ -> s "other")]) ds)]
  | Tstr_typext _ -> node "Tstr_typext" []
  | Tstr_module mb -> node "Tstr_module" ["id",(match mb.mb_id with Some i -> id i | None -> "null");
      "name",(match mb.mb_name.txt with Some x -> s x | None -> "null");
      "attributes",flag (mb.mb_attributes <> [] || mb.mb_expr.mod_attributes <> []);
      "mod",(match mb.mb_expr.mod_desc with
        | Tmod_structure st -> node "Tmod_structure" ["items",arr (List.map item st.str_items)]
        | Tmod_ident (p,_) -> node "Tmod_ident" ["path",s (Path.name p);"head",id (Path.head p);
            "global",flag (Ident.global (Path.head p));"simple",flag (match p with Path.Pident _ -> true | _ -> false)]
        | Tmod_functor _ -> node "Tmod_functor" []
        | Tmod_apply _ -> node "Tmod_apply" [] | Tmod_apply_unit _ -> node "Tmod_apply_unit" []
        | Tmod_constraint ({mod_desc = Tmod_structure st; _},_,_,_) when !lib_mode ->
            (* library mode only: a structure under a signature constraint; its
               items are reached by compiler identity (uid), never by path *)
            node "Tmod_constraint" ["items",arr (List.map item st.str_items)]
        | Tmod_constraint _ -> node "Tmod_constraint" [] | Tmod_unpack _ -> node "Tmod_unpack" [])]
  | Tstr_recmodule _ -> node "Tstr_recmodule" []
  | Tstr_modtype _ -> node "Tstr_modtype" []
  | Tstr_open _ -> node "Tstr_open" []
  | Tstr_class _ -> node "Tstr_class" []
  | Tstr_class_type _ -> node "Tstr_class_type" []
  | Tstr_include _ -> node "Tstr_include" []
  | Tstr_attribute _ -> node "Tstr_attribute" []
(* The census (generated from the pinned interfaces, total by -warn-error +8):
   the classified name of each constructor an accepted program writes. *)
let n_asttypes_arg_label : Asttypes.arg_label -> string = function
  | Asttypes.Nolabel -> "asttypes.arg_label.Nolabel"
  | Asttypes.Labelled _ -> "asttypes.arg_label.Labelled"
  | Asttypes.Optional _ -> "asttypes.arg_label.Optional"
let n_asttypes_closed_flag : Asttypes.closed_flag -> string = function
  | Asttypes.Closed -> "asttypes.closed_flag.Closed"
  | Asttypes.Open -> "asttypes.closed_flag.Open"
let n_asttypes_constant : Asttypes.constant -> string = function
  | Asttypes.Const_int _ -> "asttypes.constant.Const_int"
  | Asttypes.Const_char _ -> "asttypes.constant.Const_char"
  | Asttypes.Const_string _ -> "asttypes.constant.Const_string"
  | Asttypes.Const_float _ -> "asttypes.constant.Const_float"
  | Asttypes.Const_int32 _ -> "asttypes.constant.Const_int32"
  | Asttypes.Const_int64 _ -> "asttypes.constant.Const_int64"
  | Asttypes.Const_nativeint _ -> "asttypes.constant.Const_nativeint"
let n_asttypes_rec_flag : Asttypes.rec_flag -> string = function
  | Asttypes.Nonrecursive -> "asttypes.rec_flag.Nonrecursive"
  | Asttypes.Recursive -> "asttypes.rec_flag.Recursive"
let n_parsetree_constant_desc : Parsetree.constant_desc -> string = function
  | Parsetree.Pconst_integer _ -> "parsetree.constant_desc.Pconst_integer"
  | Parsetree.Pconst_char _ -> "parsetree.constant_desc.Pconst_char"
  | Parsetree.Pconst_string _ -> "parsetree.constant_desc.Pconst_string"
  | Parsetree.Pconst_float _ -> "parsetree.constant_desc.Pconst_float"
let n_parsetree_constructor_arguments : Parsetree.constructor_arguments -> string = function
  | Parsetree.Pcstr_tuple _ -> "parsetree.constructor_arguments.Pcstr_tuple"
  | Parsetree.Pcstr_record _ -> "parsetree.constructor_arguments.Pcstr_record"
let n_parsetree_core_type_desc : Parsetree.core_type_desc -> string = function
  | Parsetree.Ptyp_any -> "parsetree.core_type_desc.Ptyp_any"
  | Parsetree.Ptyp_var _ -> "parsetree.core_type_desc.Ptyp_var"
  | Parsetree.Ptyp_arrow _ -> "parsetree.core_type_desc.Ptyp_arrow"
  | Parsetree.Ptyp_tuple _ -> "parsetree.core_type_desc.Ptyp_tuple"
  | Parsetree.Ptyp_constr _ -> "parsetree.core_type_desc.Ptyp_constr"
  | Parsetree.Ptyp_object _ -> "parsetree.core_type_desc.Ptyp_object"
  | Parsetree.Ptyp_class _ -> "parsetree.core_type_desc.Ptyp_class"
  | Parsetree.Ptyp_alias _ -> "parsetree.core_type_desc.Ptyp_alias"
  | Parsetree.Ptyp_variant _ -> "parsetree.core_type_desc.Ptyp_variant"
  | Parsetree.Ptyp_poly _ -> "parsetree.core_type_desc.Ptyp_poly"
  | Parsetree.Ptyp_package _ -> "parsetree.core_type_desc.Ptyp_package"
  | Parsetree.Ptyp_open _ -> "parsetree.core_type_desc.Ptyp_open"
  | Parsetree.Ptyp_extension _ -> "parsetree.core_type_desc.Ptyp_extension"
  | Parsetree.Ptyp_functor _ -> "parsetree.core_type_desc.Ptyp_functor"
let n_parsetree_expression_desc : Parsetree.expression_desc -> string = function
  | Parsetree.Pexp_ident _ -> "parsetree.expression_desc.Pexp_ident"
  | Parsetree.Pexp_constant _ -> "parsetree.expression_desc.Pexp_constant"
  | Parsetree.Pexp_let _ -> "parsetree.expression_desc.Pexp_let"
  | Parsetree.Pexp_function _ -> "parsetree.expression_desc.Pexp_function"
  | Parsetree.Pexp_apply _ -> "parsetree.expression_desc.Pexp_apply"
  | Parsetree.Pexp_match _ -> "parsetree.expression_desc.Pexp_match"
  | Parsetree.Pexp_try _ -> "parsetree.expression_desc.Pexp_try"
  | Parsetree.Pexp_tuple _ -> "parsetree.expression_desc.Pexp_tuple"
  | Parsetree.Pexp_construct _ -> "parsetree.expression_desc.Pexp_construct"
  | Parsetree.Pexp_variant _ -> "parsetree.expression_desc.Pexp_variant"
  | Parsetree.Pexp_record _ -> "parsetree.expression_desc.Pexp_record"
  | Parsetree.Pexp_field _ -> "parsetree.expression_desc.Pexp_field"
  | Parsetree.Pexp_setfield _ -> "parsetree.expression_desc.Pexp_setfield"
  | Parsetree.Pexp_array _ -> "parsetree.expression_desc.Pexp_array"
  | Parsetree.Pexp_ifthenelse _ -> "parsetree.expression_desc.Pexp_ifthenelse"
  | Parsetree.Pexp_sequence _ -> "parsetree.expression_desc.Pexp_sequence"
  | Parsetree.Pexp_while _ -> "parsetree.expression_desc.Pexp_while"
  | Parsetree.Pexp_for _ -> "parsetree.expression_desc.Pexp_for"
  | Parsetree.Pexp_constraint _ -> "parsetree.expression_desc.Pexp_constraint"
  | Parsetree.Pexp_coerce _ -> "parsetree.expression_desc.Pexp_coerce"
  | Parsetree.Pexp_send _ -> "parsetree.expression_desc.Pexp_send"
  | Parsetree.Pexp_new _ -> "parsetree.expression_desc.Pexp_new"
  | Parsetree.Pexp_setinstvar _ -> "parsetree.expression_desc.Pexp_setinstvar"
  | Parsetree.Pexp_override _ -> "parsetree.expression_desc.Pexp_override"
  | Parsetree.Pexp_struct_item _ -> "parsetree.expression_desc.Pexp_struct_item"
  | Parsetree.Pexp_assert _ -> "parsetree.expression_desc.Pexp_assert"
  | Parsetree.Pexp_lazy _ -> "parsetree.expression_desc.Pexp_lazy"
  | Parsetree.Pexp_poly _ -> "parsetree.expression_desc.Pexp_poly"
  | Parsetree.Pexp_object _ -> "parsetree.expression_desc.Pexp_object"
  | Parsetree.Pexp_newtype _ -> "parsetree.expression_desc.Pexp_newtype"
  | Parsetree.Pexp_pack _ -> "parsetree.expression_desc.Pexp_pack"
  | Parsetree.Pexp_letop _ -> "parsetree.expression_desc.Pexp_letop"
  | Parsetree.Pexp_extension _ -> "parsetree.expression_desc.Pexp_extension"
  | Parsetree.Pexp_unreachable -> "parsetree.expression_desc.Pexp_unreachable"
let n_parsetree_extension_constructor_kind : Parsetree.extension_constructor_kind -> string = function
  | Parsetree.Pext_decl _ -> "parsetree.extension_constructor_kind.Pext_decl"
  | Parsetree.Pext_rebind _ -> "parsetree.extension_constructor_kind.Pext_rebind"
let n_parsetree_function_body : Parsetree.function_body -> string = function
  | Parsetree.Pfunction_body _ -> "parsetree.function_body.Pfunction_body"
  | Parsetree.Pfunction_cases _ -> "parsetree.function_body.Pfunction_cases"
let n_parsetree_function_param_desc : Parsetree.function_param_desc -> string = function
  | Parsetree.Pparam_val _ -> "parsetree.function_param_desc.Pparam_val"
  | Parsetree.Pparam_newtype _ -> "parsetree.function_param_desc.Pparam_newtype"
let n_parsetree_pattern_desc : Parsetree.pattern_desc -> string = function
  | Parsetree.Ppat_any -> "parsetree.pattern_desc.Ppat_any"
  | Parsetree.Ppat_var _ -> "parsetree.pattern_desc.Ppat_var"
  | Parsetree.Ppat_alias _ -> "parsetree.pattern_desc.Ppat_alias"
  | Parsetree.Ppat_constant _ -> "parsetree.pattern_desc.Ppat_constant"
  | Parsetree.Ppat_interval _ -> "parsetree.pattern_desc.Ppat_interval"
  | Parsetree.Ppat_tuple _ -> "parsetree.pattern_desc.Ppat_tuple"
  | Parsetree.Ppat_construct _ -> "parsetree.pattern_desc.Ppat_construct"
  | Parsetree.Ppat_variant _ -> "parsetree.pattern_desc.Ppat_variant"
  | Parsetree.Ppat_record _ -> "parsetree.pattern_desc.Ppat_record"
  | Parsetree.Ppat_array _ -> "parsetree.pattern_desc.Ppat_array"
  | Parsetree.Ppat_or _ -> "parsetree.pattern_desc.Ppat_or"
  | Parsetree.Ppat_constraint _ -> "parsetree.pattern_desc.Ppat_constraint"
  | Parsetree.Ppat_type _ -> "parsetree.pattern_desc.Ppat_type"
  | Parsetree.Ppat_lazy _ -> "parsetree.pattern_desc.Ppat_lazy"
  | Parsetree.Ppat_unpack _ -> "parsetree.pattern_desc.Ppat_unpack"
  | Parsetree.Ppat_exception _ -> "parsetree.pattern_desc.Ppat_exception"
  | Parsetree.Ppat_effect _ -> "parsetree.pattern_desc.Ppat_effect"
  | Parsetree.Ppat_extension _ -> "parsetree.pattern_desc.Ppat_extension"
  | Parsetree.Ppat_open _ -> "parsetree.pattern_desc.Ppat_open"
let n_parsetree_payload : Parsetree.payload -> string = function
  | Parsetree.PStr _ -> "parsetree.payload.PStr"
  | Parsetree.PSig _ -> "parsetree.payload.PSig"
  | Parsetree.PTyp _ -> "parsetree.payload.PTyp"
  | Parsetree.PPat _ -> "parsetree.payload.PPat"
let n_parsetree_structure_item_desc : Parsetree.structure_item_desc -> string = function
  | Parsetree.Pstr_eval _ -> "parsetree.structure_item_desc.Pstr_eval"
  | Parsetree.Pstr_value _ -> "parsetree.structure_item_desc.Pstr_value"
  | Parsetree.Pstr_primitive _ -> "parsetree.structure_item_desc.Pstr_primitive"
  | Parsetree.Pstr_type _ -> "parsetree.structure_item_desc.Pstr_type"
  | Parsetree.Pstr_typext _ -> "parsetree.structure_item_desc.Pstr_typext"
  | Parsetree.Pstr_exception _ -> "parsetree.structure_item_desc.Pstr_exception"
  | Parsetree.Pstr_module _ -> "parsetree.structure_item_desc.Pstr_module"
  | Parsetree.Pstr_recmodule _ -> "parsetree.structure_item_desc.Pstr_recmodule"
  | Parsetree.Pstr_modtype _ -> "parsetree.structure_item_desc.Pstr_modtype"
  | Parsetree.Pstr_open _ -> "parsetree.structure_item_desc.Pstr_open"
  | Parsetree.Pstr_class _ -> "parsetree.structure_item_desc.Pstr_class"
  | Parsetree.Pstr_class_type _ -> "parsetree.structure_item_desc.Pstr_class_type"
  | Parsetree.Pstr_include _ -> "parsetree.structure_item_desc.Pstr_include"
  | Parsetree.Pstr_attribute _ -> "parsetree.structure_item_desc.Pstr_attribute"
  | Parsetree.Pstr_extension _ -> "parsetree.structure_item_desc.Pstr_extension"
let n_parsetree_type_constraint : Parsetree.type_constraint -> string = function
  | Parsetree.Pconstraint _ -> "parsetree.type_constraint.Pconstraint"
  | Parsetree.Pcoerce _ -> "parsetree.type_constraint.Pcoerce"
let n_parsetree_value_constraint : Parsetree.value_constraint -> string = function
  | Parsetree.Pvc_constraint _ -> "parsetree.value_constraint.Pvc_constraint"
  | Parsetree.Pvc_coercion _ -> "parsetree.value_constraint.Pvc_coercion"
let n_typedtree_arg_or_omitted : (_,_) Typedtree.arg_or_omitted -> string = function
  | Typedtree.Arg _ -> "typedtree.arg_or_omitted.Arg"
  | Typedtree.Omitted _ -> "typedtree.arg_or_omitted.Omitted"
let n_typedtree_constructor_arguments : Typedtree.constructor_arguments -> string = function
  | Typedtree.Cstr_tuple _ -> "typedtree.constructor_arguments.Cstr_tuple"
  | Typedtree.Cstr_record _ -> "typedtree.constructor_arguments.Cstr_record"
let n_typedtree_core_type_desc : Typedtree.core_type_desc -> string = function
  | Typedtree.Ttyp_any -> "typedtree.core_type_desc.Ttyp_any"
  | Typedtree.Ttyp_var _ -> "typedtree.core_type_desc.Ttyp_var"
  | Typedtree.Ttyp_arrow _ -> "typedtree.core_type_desc.Ttyp_arrow"
  | Typedtree.Ttyp_tuple _ -> "typedtree.core_type_desc.Ttyp_tuple"
  | Typedtree.Ttyp_constr _ -> "typedtree.core_type_desc.Ttyp_constr"
  | Typedtree.Ttyp_object _ -> "typedtree.core_type_desc.Ttyp_object"
  | Typedtree.Ttyp_class _ -> "typedtree.core_type_desc.Ttyp_class"
  | Typedtree.Ttyp_alias _ -> "typedtree.core_type_desc.Ttyp_alias"
  | Typedtree.Ttyp_variant _ -> "typedtree.core_type_desc.Ttyp_variant"
  | Typedtree.Ttyp_poly _ -> "typedtree.core_type_desc.Ttyp_poly"
  | Typedtree.Ttyp_package _ -> "typedtree.core_type_desc.Ttyp_package"
  | Typedtree.Ttyp_open _ -> "typedtree.core_type_desc.Ttyp_open"
  | Typedtree.Ttyp_functor _ -> "typedtree.core_type_desc.Ttyp_functor"
let n_typedtree_exp_extra : Typedtree.exp_extra -> string = function
  | Typedtree.Texp_constraint _ -> "typedtree.exp_extra.Texp_constraint"
  | Typedtree.Texp_coerce _ -> "typedtree.exp_extra.Texp_coerce"
  | Typedtree.Texp_poly _ -> "typedtree.exp_extra.Texp_poly"
  | Typedtree.Texp_newtype _ -> "typedtree.exp_extra.Texp_newtype"
let n_typedtree_expression_desc : Typedtree.expression_desc -> string = function
  | Typedtree.Texp_ident _ -> "typedtree.expression_desc.Texp_ident"
  | Typedtree.Texp_constant _ -> "typedtree.expression_desc.Texp_constant"
  | Typedtree.Texp_let _ -> "typedtree.expression_desc.Texp_let"
  | Typedtree.Texp_function _ -> "typedtree.expression_desc.Texp_function"
  | Typedtree.Texp_apply _ -> "typedtree.expression_desc.Texp_apply"
  | Typedtree.Texp_match _ -> "typedtree.expression_desc.Texp_match"
  | Typedtree.Texp_try _ -> "typedtree.expression_desc.Texp_try"
  | Typedtree.Texp_tuple _ -> "typedtree.expression_desc.Texp_tuple"
  | Typedtree.Texp_construct _ -> "typedtree.expression_desc.Texp_construct"
  | Typedtree.Texp_variant _ -> "typedtree.expression_desc.Texp_variant"
  | Typedtree.Texp_record _ -> "typedtree.expression_desc.Texp_record"
  | Typedtree.Texp_atomic_loc _ -> "typedtree.expression_desc.Texp_atomic_loc"
  | Typedtree.Texp_field _ -> "typedtree.expression_desc.Texp_field"
  | Typedtree.Texp_setfield _ -> "typedtree.expression_desc.Texp_setfield"
  | Typedtree.Texp_array _ -> "typedtree.expression_desc.Texp_array"
  | Typedtree.Texp_ifthenelse _ -> "typedtree.expression_desc.Texp_ifthenelse"
  | Typedtree.Texp_sequence _ -> "typedtree.expression_desc.Texp_sequence"
  | Typedtree.Texp_while _ -> "typedtree.expression_desc.Texp_while"
  | Typedtree.Texp_for _ -> "typedtree.expression_desc.Texp_for"
  | Typedtree.Texp_send _ -> "typedtree.expression_desc.Texp_send"
  | Typedtree.Texp_new _ -> "typedtree.expression_desc.Texp_new"
  | Typedtree.Texp_instvar _ -> "typedtree.expression_desc.Texp_instvar"
  | Typedtree.Texp_setinstvar _ -> "typedtree.expression_desc.Texp_setinstvar"
  | Typedtree.Texp_override _ -> "typedtree.expression_desc.Texp_override"
  | Typedtree.Texp_assert _ -> "typedtree.expression_desc.Texp_assert"
  | Typedtree.Texp_lazy _ -> "typedtree.expression_desc.Texp_lazy"
  | Typedtree.Texp_object _ -> "typedtree.expression_desc.Texp_object"
  | Typedtree.Texp_pack _ -> "typedtree.expression_desc.Texp_pack"
  | Typedtree.Texp_letop _ -> "typedtree.expression_desc.Texp_letop"
  | Typedtree.Texp_unreachable -> "typedtree.expression_desc.Texp_unreachable"
  | Typedtree.Texp_extension_constructor _ -> "typedtree.expression_desc.Texp_extension_constructor"
  | Typedtree.Texp_struct_item _ -> "typedtree.expression_desc.Texp_struct_item"
let n_typedtree_extension_constructor_kind : Typedtree.extension_constructor_kind -> string = function
  | Typedtree.Text_decl _ -> "typedtree.extension_constructor_kind.Text_decl"
  | Typedtree.Text_rebind _ -> "typedtree.extension_constructor_kind.Text_rebind"
let n_typedtree_function_body : Typedtree.function_body -> string = function
  | Typedtree.Tfunction_body _ -> "typedtree.function_body.Tfunction_body"
  | Typedtree.Tfunction_cases _ -> "typedtree.function_body.Tfunction_cases"
let n_typedtree_function_param_kind : Typedtree.function_param_kind -> string = function
  | Typedtree.Tparam_pat _ -> "typedtree.function_param_kind.Tparam_pat"
  | Typedtree.Tparam_optional_default _ -> "typedtree.function_param_kind.Tparam_optional_default"
let n_typedtree_partial : Typedtree.partial -> string = function
  | Typedtree.Partial -> "typedtree.partial.Partial"
  | Typedtree.Total -> "typedtree.partial.Total"
let n_typedtree_pat_extra : Typedtree.pat_extra -> string = function
  | Typedtree.Tpat_constraint _ -> "typedtree.pat_extra.Tpat_constraint"
  | Typedtree.Tpat_type _ -> "typedtree.pat_extra.Tpat_type"
  | Typedtree.Tpat_open _ -> "typedtree.pat_extra.Tpat_open"
  | Typedtree.Tpat_unpack _ -> "typedtree.pat_extra.Tpat_unpack"
let n_typedtree_pattern_desc : type k. k Typedtree.pattern_desc -> string = function
  | Typedtree.Tpat_any -> "typedtree.pattern_desc.Tpat_any"
  | Typedtree.Tpat_var _ -> "typedtree.pattern_desc.Tpat_var"
  | Typedtree.Tpat_alias _ -> "typedtree.pattern_desc.Tpat_alias"
  | Typedtree.Tpat_constant _ -> "typedtree.pattern_desc.Tpat_constant"
  | Typedtree.Tpat_tuple _ -> "typedtree.pattern_desc.Tpat_tuple"
  | Typedtree.Tpat_construct _ -> "typedtree.pattern_desc.Tpat_construct"
  | Typedtree.Tpat_variant _ -> "typedtree.pattern_desc.Tpat_variant"
  | Typedtree.Tpat_record _ -> "typedtree.pattern_desc.Tpat_record"
  | Typedtree.Tpat_array _ -> "typedtree.pattern_desc.Tpat_array"
  | Typedtree.Tpat_lazy _ -> "typedtree.pattern_desc.Tpat_lazy"
  | Typedtree.Tpat_value _ -> "typedtree.pattern_desc.Tpat_value"
  | Typedtree.Tpat_exception _ -> "typedtree.pattern_desc.Tpat_exception"
  | Typedtree.Tpat_or _ -> "typedtree.pattern_desc.Tpat_or"
let n_typedtree_structure_item_desc : Typedtree.structure_item_desc -> string = function
  | Typedtree.Tstr_eval _ -> "typedtree.structure_item_desc.Tstr_eval"
  | Typedtree.Tstr_value _ -> "typedtree.structure_item_desc.Tstr_value"
  | Typedtree.Tstr_primitive _ -> "typedtree.structure_item_desc.Tstr_primitive"
  | Typedtree.Tstr_type _ -> "typedtree.structure_item_desc.Tstr_type"
  | Typedtree.Tstr_typext _ -> "typedtree.structure_item_desc.Tstr_typext"
  | Typedtree.Tstr_exception _ -> "typedtree.structure_item_desc.Tstr_exception"
  | Typedtree.Tstr_module _ -> "typedtree.structure_item_desc.Tstr_module"
  | Typedtree.Tstr_recmodule _ -> "typedtree.structure_item_desc.Tstr_recmodule"
  | Typedtree.Tstr_modtype _ -> "typedtree.structure_item_desc.Tstr_modtype"
  | Typedtree.Tstr_open _ -> "typedtree.structure_item_desc.Tstr_open"
  | Typedtree.Tstr_class _ -> "typedtree.structure_item_desc.Tstr_class"
  | Typedtree.Tstr_class_type _ -> "typedtree.structure_item_desc.Tstr_class_type"
  | Typedtree.Tstr_include _ -> "typedtree.structure_item_desc.Tstr_include"
  | Typedtree.Tstr_attribute _ -> "typedtree.structure_item_desc.Tstr_attribute"
let n_typedtree_module_expr_desc : Typedtree.module_expr_desc -> string = function
  | Typedtree.Tmod_ident _ -> "typedtree.module_expr_desc.Tmod_ident"
  | Typedtree.Tmod_structure _ -> "typedtree.module_expr_desc.Tmod_structure"
  | Typedtree.Tmod_functor _ -> "typedtree.module_expr_desc.Tmod_functor"
  | Typedtree.Tmod_apply _ -> "typedtree.module_expr_desc.Tmod_apply"
  | Typedtree.Tmod_apply_unit _ -> "typedtree.module_expr_desc.Tmod_apply_unit"
  | Typedtree.Tmod_constraint _ -> "typedtree.module_expr_desc.Tmod_constraint"
  | Typedtree.Tmod_unpack _ -> "typedtree.module_expr_desc.Tmod_unpack"
let n_parsetree_module_expr_desc : Parsetree.module_expr_desc -> string = function
  | Parsetree.Pmod_ident _ -> "parsetree.module_expr_desc.Pmod_ident"
  | Parsetree.Pmod_structure _ -> "parsetree.module_expr_desc.Pmod_structure"
  | Parsetree.Pmod_functor _ -> "parsetree.module_expr_desc.Pmod_functor"
  | Parsetree.Pmod_apply _ -> "parsetree.module_expr_desc.Pmod_apply"
  | Parsetree.Pmod_apply_unit _ -> "parsetree.module_expr_desc.Pmod_apply_unit"
  | Parsetree.Pmod_constraint _ -> "parsetree.module_expr_desc.Pmod_constraint"
  | Parsetree.Pmod_unpack _ -> "parsetree.module_expr_desc.Pmod_unpack"
  | Parsetree.Pmod_extension _ -> "parsetree.module_expr_desc.Pmod_extension"
let census_declarations = ["asttypes.arg_label";"asttypes.closed_flag";"asttypes.constant";"asttypes.rec_flag";"parsetree.constant_desc";"parsetree.constructor_arguments";"parsetree.core_type_desc";"parsetree.expression_desc";"parsetree.extension_constructor_kind";"parsetree.function_body";"parsetree.function_param_desc";"parsetree.module_expr_desc";"parsetree.pattern_desc";"parsetree.payload";"parsetree.structure_item_desc";"parsetree.type_constraint";"parsetree.value_constraint";"typedtree.arg_or_omitted";"typedtree.constructor_arguments";"typedtree.core_type_desc";"typedtree.exp_extra";"typedtree.expression_desc";"typedtree.extension_constructor_kind";"typedtree.function_body";"typedtree.function_param_kind";"typedtree.module_expr_desc";"typedtree.partial";"typedtree.pat_extra";"typedtree.pattern_desc";"typedtree.structure_item_desc"]
(* Attributes that change no behaviour of the pinned compiler: [@inline], [@inline
   never|always], [@inlined], [@cold] (optimisation hints), and [@zero_alloc ...], a
   static allocation check of Jane Street's compiler that upstream OCaml ignores; its
   payload may only be bare identifiers (assume, never_returns_normally, strict, opt).
   Every other attribute stays rejected. *)
(* Strings slice (Base string.ml/list.ml; accepted by the translator only with --strings,
   which reads the list "soft_attributes"): [@nontail] and [@local never] are Jane Street
   compiler (mode) hints that upstream OCaml ignores; [@tail_mod_cons] and [@tailcall]
   change only how much stack a call uses (the TMC transformation, a tail-call check),
   never a result; [@specialise never] is a flambda hint. Payloads as listed only. *)
let soft (a : Parsetree.attribute) =
  let open Parsetree in
  let words = match a.attr_payload with
    | PStr [] -> Some []
    | PStr [{pstr_desc = Pstr_eval ({pexp_desc = Pexp_ident {txt = Longident.Lident x; _}; pexp_attributes = []; _}, []); _}] -> Some [x]
    | _ -> None in
  match a.attr_name.txt, words with
  | ("nontail" | "tail_mod_cons" | "tailcall"), Some [] -> true
  | ("local" | "specialise"), Some ["never"] -> true
  | _ -> false
let soft_seen = ref []
let ignorable (a : Parsetree.attribute) =
  let open Parsetree in
  let rec words e = match e.pexp_desc with
    | Pexp_ident {txt = Longident.Lident x; _} when e.pexp_attributes = [] -> Some [x]
    | Pexp_apply (f, args) when e.pexp_attributes = [] ->
        List.fold_left (fun acc (l, a) -> match acc, l, words a with
          | Some xs, Asttypes.Nolabel, Some ys -> Some (xs @ ys) | _ -> None) (words f) args
    | _ -> None in
  let payload = match a.attr_payload with
    | PStr [] -> Some []
    | PStr [{pstr_desc = Pstr_eval (e, []); _}] -> words e
    | _ -> None in
  match a.attr_name.txt, payload with
  | ("cold" | "inlined"), Some [] -> true
  | _ when soft a -> true
  | "inline", Some ([] | ["never"] | ["always"]) -> true
  | "zero_alloc", Some ws -> List.for_all (fun w -> List.mem w ["assume"; "never_returns_normally"; "strict"; "opt"]) ws
  | _ -> false
(* The attributes neither recorded nor censused: library mode (--lib) keeps its own
   list (neutral_attribute, FEATURES.md "Library mode"); the default and extended
   modes the one above. *)
let attr_ignorable a = if !lib_mode then neutral_attribute a else ignorable a
(* A type annotation `(_, ..., _) CamlinternalFormatBasics.format6` (ppx_custom_printf
   writes it around a format literal): inert, its subtree is not censused, so its `_`
   arguments are not Ptyp_any rejections. Only this exact constructor path. *)
let format_type (t : Parsetree.core_type) = match t.ptyp_desc with
  | Parsetree.Ptyp_constr ({txt = Longident.Ldot ({txt = Longident.Lident "CamlinternalFormatBasics"; _}, {txt = ("format6" | "format4"); _}); _}, _) -> true
  | _ -> false
let format_ctype (t : Typedtree.core_type) = match t.ctyp_desc with
  | Ttyp_constr (p,_,_) -> (match Path.name p with "CamlinternalFormatBasics.format6" | "CamlinternalFormatBasics.format4" -> true | _ -> false)
  | _ -> false
let census_parsetree tree =
  let seen = ref [] in
  let add x = seen := x :: !seen in
  let open Parsetree in
  let const c = add (n_parsetree_constant_desc c.pconst_desc) in
  let it = { Ast_iterator.default_iterator with
    typ = (fun it t -> if not (format_type t) then begin add (n_parsetree_core_type_desc t.ptyp_desc);
      (match t.ptyp_desc with Ptyp_arrow (l,_,_) -> add (n_asttypes_arg_label l) | _ -> ());
      Ast_iterator.default_iterator.typ it t end);
    expr = (fun it e -> add (n_parsetree_expression_desc e.pexp_desc);
      if !opaque_papp e then () else begin
      (match e.pexp_desc with
       | Pexp_constant c -> const c
       | Pexp_let (rf,_,_) -> add (n_asttypes_rec_flag rf)
       | Pexp_function (ps,c,b) ->
           List.iter (fun p -> add (n_parsetree_function_param_desc p.pparam_desc);
             match p.pparam_desc with Pparam_val (l,_,_) -> add (n_asttypes_arg_label l) | _ -> ()) ps;
           Option.iter (fun c -> add (n_parsetree_type_constraint c)) c;
           add (n_parsetree_function_body b)
       | Pexp_apply (_,args) -> List.iter (fun (l,_) -> add (n_asttypes_arg_label l)) args
       | _ -> ());
      Ast_iterator.default_iterator.expr it e end);
    pat = (fun it p -> add (n_parsetree_pattern_desc p.ppat_desc);
      (match p.ppat_desc with
       | Ppat_constant c -> const c
       | Ppat_interval (a,b) -> const a; const b
       | Ppat_tuple (_,cf) -> add (n_asttypes_closed_flag cf)
       | _ -> ());
      Ast_iterator.default_iterator.pat it p);
    structure_item = (fun it i -> add (n_parsetree_structure_item_desc i.pstr_desc);
      (match i.pstr_desc with Pstr_value (rf,_) -> add (n_asttypes_rec_flag rf) | _ -> ());
      Ast_iterator.default_iterator.structure_item it i);
    value_binding = (fun it v -> Option.iter (fun c -> add (n_parsetree_value_constraint c)) v.pvb_constraint;
      Ast_iterator.default_iterator.value_binding it v);
    extension_constructor = (fun it x -> add (n_parsetree_extension_constructor_kind x.pext_kind);
      (match x.pext_kind with Pext_decl (_,a,_) -> add (n_parsetree_constructor_arguments a) | _ -> ());
      Ast_iterator.default_iterator.extension_constructor it x);
    module_expr = (fun it m -> add (n_parsetree_module_expr_desc m.pmod_desc); Ast_iterator.default_iterator.module_expr it m);
    attribute = (fun it a -> if not (attr_ignorable a) then begin
      add (n_parsetree_payload a.attr_payload); Ast_iterator.default_iterator.attribute it a end) } in
  it.structure it tree; !seen
let census_typedtree st =
  let seen = ref [] in
  let add x = seen := x :: !seen in
  let tpat : type k. Tast_iterator.iterator -> k general_pattern -> unit = fun it p ->
    add (n_typedtree_pattern_desc p.pat_desc);
    List.iter (fun (x,_,_) -> add (n_typedtree_pat_extra x)) p.pat_extra;
    (match p.pat_desc with Tpat_constant c -> add (n_asttypes_constant c) | _ -> ());
    Tast_iterator.default_iterator.pat it p in
  let it = { Tast_iterator.default_iterator with
    (* `Ttyp_poly ([], t)` is how the typer wraps a record field's monomorphic type: no
       type variable, the same type as t; not censused (its subtree is). *)
    typ = (fun it t -> if not (format_ctype t) then begin
      (match t.ctyp_desc with Ttyp_poly ([], _) -> () | d -> add (n_typedtree_core_type_desc d));
      (match t.ctyp_desc with Ttyp_arrow (l,_,_) -> add (n_asttypes_arg_label l) | _ -> ());
      Tast_iterator.default_iterator.typ it t end);
    expr = (fun it e -> add (n_typedtree_expression_desc e.exp_desc);
      List.iter (fun (x,_,_) -> add (n_typedtree_exp_extra x)) e.exp_extra;
      if !opaque_app e then () else begin
      (match e.exp_desc with
       | Texp_constant c -> add (n_asttypes_constant c)
       | Texp_let (rf,_,_) -> add (n_asttypes_rec_flag rf)
       | Texp_function (ps,b) ->
           List.iter (fun p -> add (n_asttypes_arg_label p.fp_arg_label); add (n_typedtree_partial p.fp_partial);
             add (n_typedtree_function_param_kind p.fp_kind)) ps;
           add (n_typedtree_function_body b);
           (match b with Tfunction_cases c -> add (n_typedtree_partial c.partial);
              Option.iter (fun x -> add (n_typedtree_exp_extra x)) c.exp_extra | _ -> ())
       | Texp_apply (_,args) -> List.iter (fun (l,a) -> add (n_asttypes_arg_label l); add (n_typedtree_arg_or_omitted a)) args
       | Texp_match (_,_,_,p) -> add (n_typedtree_partial p)
       | _ -> ());
      Tast_iterator.default_iterator.expr it e end);
    pat = tpat;
    structure_item = (fun it i -> add (n_typedtree_structure_item_desc i.str_desc);
      (match i.str_desc with Tstr_value (rf,_) -> add (n_asttypes_rec_flag rf) | _ -> ());
      Tast_iterator.default_iterator.structure_item it i);
    extension_constructor = (fun it x -> add (n_typedtree_extension_constructor_kind x.ext_kind);
      (match x.ext_kind with Text_decl (_,a,_) -> add (n_typedtree_constructor_arguments a) | _ -> ());
      Tast_iterator.default_iterator.extension_constructor it x);
    module_expr = (fun it m -> add (n_typedtree_module_expr_desc m.mod_desc); Tast_iterator.default_iterator.module_expr it m) } in
  it.structure it st; !seen
(* --graph: per declaration of the three interfaces, the type names each
   constructor (or record field, or manifest) mentions; features_test.py computes
   from it the declarations reachable through handled constructors. *)
let graph dir =
  let open Parsetree in
  let rec refs acc t = match t.ptyp_desc with
    | Ptyp_constr (l,ts) -> List.fold_left refs (String.concat "." (Longident.flatten l.txt) :: acc) ts
    | Ptyp_tuple ts -> List.fold_left (fun a (_,t) -> refs a t) acc ts
    | Ptyp_arrow (_,a,b) -> refs (refs acc a) b
    | Ptyp_poly (_,t) | Ptyp_alias (t,_) -> refs acc t
    | Ptyp_any | Ptyp_var _ -> acc
    | _ -> failwith "graph: unexpected interface type" in
  let names ts = arr (List.map s ts) in
  List.iter (fun name ->
    let file = Filename.concat dir (name ^ ".mli") in
    let ic = open_in file in let lb = Lexing.from_channel ic in Location.init lb file;
    let sg = Parse.interface lb in close_in ic;
    List.iter (fun i -> match i.psig_desc with
      | Psig_type (_,ds) -> List.iter (fun d ->
          let fields ls = List.map (fun l -> l.pld_name.txt, names (refs [] l.pld_type)) ls in
          let kind, body = match d.ptype_kind with
            | Ptype_variant cs -> "variant", List.map (fun c -> c.pcd_name.txt, names (match c.pcd_args with
                | Pcstr_tuple ts -> List.fold_left refs [] ts
                | Pcstr_record ls -> List.concat_map (fun l -> refs [] l.pld_type) ls)) cs
            | Ptype_record ls -> "record", fields ls
            | Ptype_abstract -> "other", ["=", names (match d.ptype_manifest with Some t -> refs [] t | None -> [])]
            | Ptype_open | Ptype_external _ -> failwith "graph: open or external type" in
          print_endline (arr [s name; s d.ptype_name.txt; s kind; obj body])) ds
      | _ -> ()) sg) ["typedtree";"asttypes";"parsetree"]
let kinds dir =
  List.iter (fun name ->
    let file = Filename.concat dir (name ^ ".mli") in
    let ic = open_in file in let lb = Lexing.from_channel ic in Location.init lb file;
    let sg = Parse.interface lb in close_in ic;
    List.iter (fun i -> match i.Parsetree.psig_desc with
      | Parsetree.Psig_type (_,ds) -> List.iter (fun d -> match d.Parsetree.ptype_kind with
        | Parsetree.Ptype_variant cs -> List.iter (fun c -> Printf.printf "%s.%s.%s\n" name d.Parsetree.ptype_name.txt c.Parsetree.pcd_name.txt) cs
        | _ -> ()) ds
      | _ -> ()) sg) ["typedtree";"asttypes";"parsetree"]
(* The oracle's depth-counted copy (Conformance/oracle/oracle.py): every top-level
   function body runs under Lhl_depth.call, which counts nested calls exactly as
   OCaml.callFunc does. Function cases become an explicit last parameter and a
   match (the frontend accepts only total ones). Anything else is an error. *)
let instrument ?(opaque = []) src out =
  let open Parsetree in
  let ic = open_in_bin src in let lb = Lexing.from_channel ic in
  (* The base name, as in the compiled program's own Assert_failure payloads (ocamlopt
     run in the source's directory on its base name). *)
  Location.init lb (Filename.basename src);
  let st = Parse.implementation lb in close_in ic;
  let loc = Location.none in
  let lid l = Location.mkloc (Longident.unflatten l |> Option.get) loc in
  let param p = {pparam_loc=loc; pparam_desc=Pparam_val (Asttypes.Nolabel,None,p)} in
  let call body = Ast_helper.Exp.apply (Ast_helper.Exp.ident (lid ["Lhl_depth";"call"]))
    [Asttypes.Nolabel, Ast_helper.Exp.function_ [param (Ast_helper.Pat.construct (lid ["()"]) None)] None (Pfunction_body body)] in
  let rec no_fun e = match e.pexp_desc with
    | Pexp_function _ -> failwith "instrument: curried function body"
    | Pexp_constraint (e,_) -> no_fun e
    | _ -> () in
  (* An opaque raise (translator --opaque-raise): the translation raises an
     exception named after the function; the copy turns any exception of its body
     into Lhl_depth.Opaque name (printed as that exception) and a normal return
     into the line OPAQUE_RETURNED, a divergence. Not depth-counted (not a
     translated call). *)
  let opaque_body name body =
    let open Ast_helper in
    let str x = Exp.constant (Const.string x) in
    Exp.match_ body
      [Exp.case (Pat.any ()) (Exp.sequence
         (Exp.apply (Exp.ident (lid ["print_endline"])) [Asttypes.Nolabel, str "OPAQUE_RETURNED"])
         (Exp.apply (Exp.ident (lid ["exit"])) [Asttypes.Nolabel, Exp.constant (Const.int 0)]));
       Exp.case (Pat.exception_ (Pat.any ()))
         (Exp.apply (Exp.ident (lid ["raise"])) [Asttypes.Nolabel,
            Exp.construct (lid ["Lhl_depth";"Opaque"]) (Some (str name))])] in
  let cur = ref "" in
  let vb_name vb = match vb.pvb_pat.ppat_desc with Ppat_var {txt; _} -> txt | _ -> "" in
  let call body = if List.mem !cur opaque then opaque_body !cur body else call body in
  let rec fn e = match e.pexp_desc with
    | Pexp_constraint (f,t) -> {e with pexp_desc = Pexp_constraint (fn f,t)}
    | Pexp_function (ps,c,Pfunction_body b) -> no_fun b; {e with pexp_desc = Pexp_function (ps,c,Pfunction_body (call b))}
    | Pexp_function (ps,c,Pfunction_cases (cs,_,[])) ->
        let x = "lhl#arg" in
        let p = Ast_helper.Pat.var (Location.mkloc x loc) in
        let p,c = match c with
          | None -> p,None
          | Some (Pconstraint {ptyp_desc=Ptyp_arrow (Asttypes.Nolabel,a,r);ptyp_attributes=[];_}) -> Ast_helper.Pat.constraint_ p a, Some (Pconstraint r)
          | Some _ -> failwith "instrument: function cases constraint" in
        let m = Ast_helper.Exp.match_ (Ast_helper.Exp.ident (lid [x])) cs in
        {e with pexp_desc = Pexp_function (ps @ [param p],c,Pfunction_body (call m))}
    | _ -> failwith "instrument: top-level function required" in
  (* Every function inside a body (a local function or a lambda, lifted by the extended
     translator to a function Lean calls with one frame) is counted too: the mapper
     instruments every Pexp_function below the root; the root is instrumented by fn. *)
  let rec mapper = { Ast_mapper.default_mapper with expr = (fun m e ->
    let e = Ast_mapper.default_mapper.expr m e in
    match e.pexp_desc with Pexp_function _ -> fn e | _ -> e) }
  and inner e = Ast_mapper.default_mapper.expr mapper e in
  (* An opaque raise's body is not translated: only its root is wrapped (opaque_body),
     its inner functions stay as they are. *)
  let fn e = if List.mem !cur opaque then fn e else fn (inner e) in
  (* Module structures are instrumented item by item, as the translator flattens them;
     an alias binding (let f = M.g) is not a call and stays as it is. *)
  let rec items st = List.map (fun i -> match i.pstr_desc with
    | Pstr_value (rf,vbs) -> {i with pstr_desc = Pstr_value (rf, List.map (fun vb ->
        match vb.pvb_expr.pexp_desc with
        (* [@tail_mod_cons] (strings slice): wrapping the body in Lhl_depth.call would take
           its calls out of TMC position and change their evaluation order; such a function
           is left uncounted (its frames are not counted by the oracle: conformance programs
           keep TMC recursion far below the bound, FEATURES.md). *)
        | _ when List.exists (fun (a : attribute) -> a.attr_name.txt = "tail_mod_cons") vb.pvb_attributes -> vb
        | Pexp_function _ | Pexp_constraint ({pexp_desc = Pexp_function _; _},_) ->
            cur := vb_name vb;
            {vb with pvb_expr = fn vb.pvb_expr}
        (* `let t = <table> in fun ...` (extended slice): the function under the let. *)
        | Pexp_let (rf, b, ({pexp_desc = Pexp_function _; _} as f)) ->
            cur := vb_name vb;
            {vb with pvb_expr = {vb.pvb_expr with pexp_desc = Pexp_let (rf, b, fn f)}}
        (* Not a function (an alias, or a value outside a slice): no call to count. *)
        | _ -> vb) vbs)}
    | Pstr_exception _ -> i
    (* Outside a slice, never translated or called by translated code: unchanged. *)
    | Pstr_type _ | Pstr_primitive _ | Pstr_modtype _ -> i
    (* Extended slice: module aliases and opens bind no code that runs. *)
    | Pstr_module {pmb_expr = {pmod_desc = Pmod_ident _; _}; _} | Pstr_open _ -> i
    | Pstr_module ({pmb_expr = {pmod_desc = Pmod_structure s; _} as me; _} as mb) ->
        {i with pstr_desc = Pstr_module {mb with pmb_expr = {me with pmod_desc = Pmod_structure (items s)}}}
    (* Library mode only (translator --lib-src, which accepts no function
       defined by them): includes and non-structure modules hold no translated
       function body, so there is no call to count. *)
    | Pstr_module ({pmb_expr = {pmod_desc = Pmod_constraint ({pmod_desc = Pmod_structure s; _} as se, mt); _} as me; _} as mb)
      when !lib_mode ->
        {i with pstr_desc = Pstr_module {mb with pmb_expr = {me with pmod_desc = Pmod_constraint ({se with pmod_desc = Pmod_structure (items s)}, mt)}}}
    | (Pstr_include _ | Pstr_module _) when !lib_mode -> i
    | _ -> failwith "instrument: structure item") st in
  let st = items st in
  Pparse.write_ast Pparse.Structure out st
let () =
  if Config.version <> "5.5.1" then failwith "wrong compiler-libs version";
  if Sys.argv.(1) = "--kinds" then kinds Sys.argv.(2)
  else if Sys.argv.(1) = "--graph" then graph Sys.argv.(2)
  else if Sys.argv.(1) = "--census" then List.iter print_endline census_declarations
  else if Sys.argv.(1) = "--instrument" then
    (lib_mode := List.mem "--lib" (Array.to_list Sys.argv);
    instrument ~opaque:(List.filter (fun a -> a <> "--lib") (Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv - 4)))) Sys.argv.(2) Sys.argv.(3))
  else begin
    (* --lib UNIT ROOT=OBJDIR...: library mode. The unit's cmt is found in the
       object directories (a dune build); its source is the file the compiler
       read (cmt_sourcefile under that build's ROOT: the text .ml, or the binary
       AST a ppx wrote), checked against the cmt's source digest. *)
    let lib = Sys.argv.(1) = "--lib" in
    let argv =
      if not lib then Sys.argv
      else begin
        let rest = Array.to_list (Array.sub Sys.argv 3 (Array.length Sys.argv - 3)) in
        let pre = "--opaque=" in
        let is_op a = String.starts_with ~prefix:pre a in
        Lib.opaque := List.map (fun a -> String.sub a (String.length pre) (String.length a - String.length pre)) (List.filter is_op rest);
        Lib.dirs := List.map (fun a -> match String.index_opt a '=' with
          | Some i -> (String.sub a 0 i, String.sub a (i+1) (String.length a - i - 1))
          | None -> failwith "--lib: ROOT=OBJDIR expected") (List.filter (fun a -> not (is_op a)) rest);
        let u = Sys.argv.(2) in
        match Lib.find_cmt u with
        | None -> failwith ("--lib: no cmt for unit " ^ u)
        | Some (r, f) ->
          Lib.root := r;
          let c = Cmt_format.read_cmt f in
          let src = match c.cmt_sourcefile with
            | Some x -> if Filename.is_relative x then Filename.concat r x else x
            | None -> failwith "--lib: cmt without a source file" in
          (match c.cmt_source_digest with
           | Some d when Sys.file_exists src && Digest.BLAKE128.equal d (Digest.BLAKE128.file src) -> ()
           | _ -> failwith ("--lib: source does not match the cmt digest: " ^ src));
          ident_target := Lib.target_json;
          lib_mode := true;
          let heads = Hashtbl.create 8 in
          opaque_app := (fun e -> match e.exp_desc with
            | Texp_apply ({exp_desc = Texp_ident (_,lid,_); _}, _) ->
              (match Lib.target_uid lid with
               | Some (u, id) when List.mem (u ^ "." ^ string_of_int id) !Lib.opaque ->
                 Hashtbl.replace heads (Lib.key lid) (); true
               | _ -> false)
            | _ -> false);
          opaque_papp := (fun e -> match e.pexp_desc with
            | Pexp_apply ({pexp_desc = Pexp_ident lid; _}, _) -> Hashtbl.mem heads (Lib.key lid)
            | _ -> false);
          abstract_rule := Lib.abstract;
          [| Sys.argv.(0); f; src |]
      end in
    let attrs = ref [] and ints = ref [] in
    let tree =
      let ic = open_in_bin argv.(2) in
      let magic = Config.ast_impl_magic_number in
      let head = try really_input_string ic (String.length magic) with End_of_file -> "" in
      if lib && head = magic then begin
        ignore (input_value ic : string);
        let (t : Parsetree.structure) = input_value ic in close_in ic; t
      end else begin
        close_in ic;
        let ic = open_in argv.(2) in let lb = Lexing.from_channel ic in Location.init lb argv.(2);
        let t = Parse.implementation lb in close_in ic; t
      end in
    let const c = match c.Parsetree.pconst_desc with
      | Parsetree.Pconst_integer (raw,suffix) -> ints := obj ["raw",s raw;"suffix",(match suffix with None -> "false" | Some c -> s (String.make 1 c))] :: !ints
      | _ -> () in
    let it = { Ast_iterator.default_iterator with
      attribute = (fun _ a -> if not !lib_mode && soft a then soft_seen := s a.Parsetree.attr_name.txt :: !soft_seen
        else if not (attr_ignorable a) then attrs := s a.Parsetree.attr_name.txt :: !attrs);
      expr = (fun it e -> (match e.Parsetree.pexp_desc with Parsetree.Pexp_constant c -> const c | _ -> ()); Ast_iterator.default_iterator.expr it e);
      pat = (fun it p -> (match p.Parsetree.ppat_desc with Parsetree.Ppat_constant c -> const c | _ -> ()); Ast_iterator.default_iterator.pat it p) } in
    it.structure it tree;
    let cmt = Cmt_format.read_cmt argv.(1) in
    match cmt.cmt_annots with
    | Implementation st ->
        (* Type abbreviations are expanded in the structure's final environment,
           rebuilt from the cmt by the compiler's Envaux over the cmt's load path
           (library mode: relative to the build root, since dune's builddir is a
           sandbox name). *)
        let lp = cmt.cmt_loadpath in
        let bdir = if lib then !Lib.root else cmt.cmt_builddir in
        let abs d = if Filename.is_relative d then Filename.concat bdir d else d in
        Load_path.init ~auto_include:Load_path.no_auto_include
          ~visible:(bdir :: List.map abs lp.Load_path.visible)
          ~hidden:(List.map abs lp.Load_path.hidden);
        tenv := (try Envaux.env_of_only_summary st.str_final_env with _ -> Env.empty);
        if lib then (Lib.load_occurrences cmt; Lib.current_unit := cmt.cmt_modname);
        let census = List.sort_uniq compare (census_parsetree tree @ census_typedtree st) in
        (* Per item (recursively through module structures): the census of that item
           alone, Typedtree and its Parsetree counterpart (1:1 without ppx; a mismatch
           is an error), so a slice is censused exactly. *)
        let rec items (ts : Typedtree.structure_item list) (ps : Parsetree.structure) =
          if List.length ts <> List.length ps then failwith "census: structure item count mismatch";
          arr (List.map2 (fun ti pi ->
            let c = List.sort_uniq compare (census_parsetree [pi] @ census_typedtree {st with str_items = [ti]}) in
            let sub = match ti.str_desc, pi.Parsetree.pstr_desc with
              | Tstr_module {mb_expr = {mod_desc = Tmod_structure t; _}; _},
                Parsetree.Pstr_module {pmb_expr = {pmod_desc = Parsetree.Pmod_structure p; _}; _} ->
                  ["sub", items t.str_items p]
              | Tstr_module {mb_expr = {mod_desc = Tmod_constraint ({mod_desc = Tmod_structure t; _},_,_,_); _}; _},
                Parsetree.Pstr_module {pmb_expr = ({pmod_desc = Parsetree.Pmod_constraint ({pmod_desc = Parsetree.Pmod_structure p; _},_); _}
                                                   | {pmod_desc = Parsetree.Pmod_structure p; _}); _}
                when lib ->
                  (* an explicit constraint, or the implicit one the typer adds
                     when an .mli constrains the module (Tmodtype_implicit) *)
                  ["sub", items t.str_items p]
              | Tstr_module _, _ -> []
              | _ -> [] in
            let iattrs = ref [] and iints = ref [] in
            let iconst c = match c.Parsetree.pconst_desc with
              | Parsetree.Pconst_integer (raw,suffix) -> iints := obj ["raw",s raw;"suffix",(match suffix with None -> "false" | Some c -> s (String.make 1 c))] :: !iints
              | _ -> () in
            let iit = { Ast_iterator.default_iterator with
              attribute = (fun _ a -> if not (neutral_attribute a) then iattrs := s a.Parsetree.attr_name.txt :: !iattrs);
              expr = (fun it e -> (match e.Parsetree.pexp_desc with Parsetree.Pexp_constant c -> iconst c | _ -> ()); Ast_iterator.default_iterator.expr it e);
              pat = (fun it p -> (match p.Parsetree.ppat_desc with Parsetree.Ppat_constant c -> iconst c | _ -> ()); Ast_iterator.default_iterator.pat it p) } in
            iit.structure_item iit pi;
            obj (["item", item ti; "census", arr (List.map s c); "attributes", arr (List.rev !iattrs);
                  "integers", arr (List.rev !iints)] @ sub)) ts ps) in
        print_endline (obj ["items",arr (List.map item st.str_items);"attributes",arr !attrs;"soft_attributes",arr !soft_seen;"integers",arr !ints;
          "census",arr (List.map s census);"sliced",items st.str_items tree;
          "unit",s cmt.cmt_modname;"source",s argv.(2);"imm64_errors",arr (List.map s !Lib.imm64_err)])
    | _ -> failwith "cmt is not Implementation"
  end
