(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
(* lhl-strings
*)
(* lhl-depth: 3000
*)
(* lhl-hidden-arg: raise_s:message:sexp_of_string
*)
(* --strings, the program forms of Base's string.ml: function values
   wherever a function type is expected (returned, chosen by a match, let-bound, a lambda in a
   match arm, an optional parameter's default), top-level partial applications (also of a
   function returning a function), top-level chains of local functions, [@tail_mod_cons]
   evaluation order, printf raises with effectful arguments, exception or-patterns in
   handlers, polymorphic variants with arguments, %compare on chars, an
   immutable record field in an hidden argument. *)
external length : string -> int = "%string_length"
external unsafe_get : string -> int -> char = "%string_unsafe_get"
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( = ) : int -> int -> bool = "%equal"
external ( < ) : int -> int -> bool = "%lessthan"
external ( <= ) : int -> int -> bool = "%lessequal"
external ( >= ) : int -> int -> bool = "%greaterequal"
external ( || ) : bool -> bool -> bool = "%sequor"
external ( && ) : bool -> bool -> bool = "%sequand"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
external ( := ) : 'a ref -> 'a -> unit = "%setfield0"
external poly_equal : 'a -> 'a -> bool = "%equal"
external compare : 'a -> 'a -> int = "%compare"
external code : char -> int = "%identity"
let rec mem (c : char) (l : char list) : bool = match l with [] -> false | d :: r -> poly_equal c d || mem c r
let char_equal (a : char) (b : char) = poly_equal a b
let log = ref []
let note (x : int) = log := x :: !log

(* function values: returned, chosen by a match, let-bound, lambdas in match arms *)
let is_space (c : char) : bool = char_equal c ' '
let is_a (c : char) : bool = char_equal c 'a'
let pick (b : bool) = match b with true -> is_space | false -> is_a
let use_pick (b : bool) (c : char) : bool = let f = pick b in f c
let pick_lambda (k : int) =
  match k with 0 -> (fun c -> char_equal c 'x') | 1 -> (fun c -> char_equal c 'y' || is_a c) | _ -> is_space
let use_lambda (k : int) (c : char) : bool = (pick_lambda k) c
let capture (s : string) =
  let n = length s in
  if n = 0 then (fun (i : int) -> i) else (fun i -> i + n)
let use_capture (s : string) (i : int) : int = let f = capture s in f i
let head_order (k : int) (c : char) : bool * int list =
  log := [];
  let r = (note 0; pick_lambda k) (note 1; c) in
  (r, !log)
(* an optional parameter whose default is a top-level function *)
let count ?(drop = is_space) (s : string) : int =
  let k = ref 0 in
  for i = 0 to length s - 1 do if drop (unsafe_get s i) then k := !k + 1 done;
  !k
let count_default (s : string) : int = count s
let count_a (s : string) : int = count ~drop:is_a s

(* top-level partial applications, of a function returning a function too *)
let gen ~flag ?(pos = 0) (s : string) ~(pat : char) : int =
  let r = ref (-1) in
  for i = length s - 1 downto pos do
    if (if flag then char_equal (unsafe_get s i) pat else not (char_equal (unsafe_get s i) pat)) then r := i
  done;
  !r
let spec = gen ~flag:true
let spec_not = gen ~flag:false
let first (s : string) (c : char) : int = spec s ~pat:c
let first_from (s : string) (p : int) (c : char) : int = spec ~pos:p s ~pat:c
let replace ?pos (t : string) ~(in_ : string) ~(with_ : string) : string =
  match pos with None -> t | Some p -> if p = 0 then with_ else in_
let gen2 ~(cs : bool) ?pos (t : string) ~(pattern : string) =
  replace ?pos (if cs then pattern else t) ~in_:t
let spec2 = gen2 ~cs:true
let spec2_n = gen2 ~cs:false
let pred_with = gen ~flag:true ~pos:1

(* top-level chains of local functions *)
let find =
  let not_found () = raise Not_found in
  let find (s : string) (c : char) ~not_found =
    let rec loop i = if i >= length s then not_found () else if char_equal (unsafe_get s i) c then i else loop (i + 1) in
    loop 0
  in
  fun s c -> find s c ~not_found
let find2 =
  let not_found () = raise Exit in
  let find2 (s : string) (c : char) =
    let rec loop i = if i >= length s then not_found () else if char_equal (unsafe_get s i) c then i else loop (i + 1) in
    loop 0
  in
  find2
let sum_codes =
  let rec loop (s : string) i acc = if i = length s then acc else loop s (i + 1) (acc + code (unsafe_get s i)) in
  fun s -> loop s 0 0

(* exception or-patterns in a handler *)
let either (s : string) (c : char) : int = try find s c with Not_found | Exit -> -1
let either2 (s : string) (c : char) : int = try find2 s c with Not_found | Exit -> -2

(* [@tail_mod_cons]: the other constructor argument before the call *)
let[@tail_mod_cons] rec tmc_map (l : int list) : int list =
  match l with [] -> [] | x :: tl -> (note x; x + 1) :: tmc_map tl
let tmc_order (l : int list) : int list * int list = log := []; let r = tmc_map l in (r, !log)
let[@tail_mod_cons] rec tmc_two (l : int list) : int list =
  match l with [] -> [] | [ x ] -> [ x ] | x :: y :: tl -> x :: (note y; y) :: tmc_two tl
let tmc_order2 (l : int list) : int list * int list = log := []; let r = tmc_two l in (r, !log)

(* printf raises with effectful arguments: evaluated right to left, then the raise *)
let invalid_argf fmt = Printf.ksprintf (fun s () -> invalid_arg s) fmt
let printf_order (x : int) : int list =
  log := [];
  (try invalid_argf "%d %s %d" (note 1; x) (note 2; "s") (note 3; x + 1) () with Invalid_argument _ -> ());
  !log

(* polymorphic variants with arguments *)
let split_like (s : string) ~on =
  let is_delim = match on with `char c' -> (fun c -> char_equal c c') | `char_list l -> (fun c -> mem c l) in
  let k = ref 0 in
  for i = 0 to length s - 1 do if is_delim (unsafe_get s i) then k := !k + 1 done;
  !k
let on_char (s : string) (c : char) : int = split_like s ~on:(`char c)
let on_chars (s : string) (c : char) (d : char) : int = split_like s ~on:(`char_list [ c; d ])
let tag_of (b : bool) : int = match (if b then `char 'a' else `none) with `char _ -> 1 | `none -> 0

(* %compare on chars and ints (caml_csel_value, Base's Bool0.select, is a C stub of
   ocaml_intrinsics_kernel the oracle cannot link: evidence in FEATURES.md) *)
let cmp_char (a : char) (b : char) : int = compare a b
let cmp_int (a : int) (b : int) : int = compare a b

(* an immutable record field in an hidden argument *)
type pat = { pattern : string; cs : bool }
exception Raise_s
let raise_s _ = raise Raise_s
let message (s : string) (_ : (string * int) list) : int = length s
let sexp_of_string (s : string) : int = length s
let find_exn (t : pat) (s : string) : int =
  if t.cs && length s >= length t.pattern then length s else raise_s (message "not found" [ "p", sexp_of_string t.pattern ])
let mk (p : string) (b : bool) : int = find_exn { pattern = p; cs = b } "abc"

(* lhl-case: use_pick [true, {"char":32}]
*)
(* lhl-case: use_pick [false, {"char":32}]
*)
(* lhl-case: use_pick [false, {"char":97}]
*)
(* lhl-case: use_lambda [0, {"char":120}]
*)
(* lhl-case: use_lambda [1, {"char":97}]
*)
(* lhl-case: use_lambda [1, {"char":120}]
*)
(* lhl-case: use_lambda [7, {"char":32}]
*)
(* lhl-case: use_capture [{"str":""}, 5]
*)
(* lhl-case: use_capture [{"str":"abc"}, 5]
*)
(* lhl-case: head_order [1, {"char":97}]
*)
(* lhl-case: count_default [{"str":" a b  "}]
*)
(* lhl-case: count_a [{"str":" a b a "}]
*)
(* lhl-case: first [{"str":"hello"}, {"char":108}]
*)
(* lhl-case: first [{"str":"hello"}, {"char":122}]
*)
(* lhl-case: first_from [{"str":"hello"}, 3, {"char":108}]
*)
(* lhl-case: first_from [{"str":"hello"}, 4, {"char":108}]
*)
(* lhl-case: spec_not [{"some":0}, {"str":"aab"}, {"char":97}]
*)
(* lhl-case: spec_not [null, {"str":"aaa"}, {"char":97}]
*)
(* lhl-case: spec2 [null, {"str":"t"}, {"str":"p"}, {"str":"w"}]
*)
(* lhl-case: spec2 [{"some":0}, {"str":"t"}, {"str":"p"}, {"str":"w"}]
*)
(* lhl-case: spec2 [{"some":1}, {"str":"t"}, {"str":"p"}, {"str":"w"}]
*)
(* lhl-case: spec2_n [null, {"str":"t"}, {"str":"p"}, {"str":"w"}]
*)
(* lhl-case: pred_with [{"str":"aba"}, {"char":97}]
*)
(* lhl-case: find [{"str":"hello"}, {"char":111}]
*)
(* lhl-case: find [{"str":"hello"}, {"char":122}]
*)
(* lhl-case: find2 [{"str":"hello"}, {"char":122}]
*)
(* lhl-case: sum_codes [{"str":"AB"}]
*)
(* lhl-case: either [{"str":"hello"}, {"char":122}]
*)
(* lhl-case: either [{"str":"hello"}, {"char":104}]
*)
(* lhl-case: either2 [{"str":"hello"}, {"char":122}]
*)
(* lhl-case: tmc_order [[1,2,3]]
*)
(* lhl-case: tmc_order [[]]
*)
(* lhl-case: tmc_order2 [[1,2,3,4,5]]
*)
(* lhl-case: printf_order [5]
*)
(* lhl-case: on_char [{"str":"a,b,,c"}, {"char":44}]
*)
(* lhl-case: on_chars [{"str":"a,b;,c"}, {"char":44}, {"char":59}]
*)
(* lhl-case: tag_of [true]
*)
(* lhl-case: tag_of [false]
*)
(* lhl-case: cmp_char [{"char":97}, {"char":98}]
*)
(* lhl-case: cmp_char [{"char":255}, {"char":0}]
*)
(* lhl-case: cmp_char [{"char":7}, {"char":7}]
*)
(* lhl-case: cmp_int [-5, 3]
*)
(* lhl-case: mk [{"str":"ab"}, true]
*)
(* lhl-case: mk [{"str":"abcd"}, true]
*)
(* lhl-case: mk [{"str":"ab"}, false]
*)
