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
(* lhl-sort
*)
(* lhl-depth: 3000
*)
(* --sort, the program forms of Base's binary_search.ml and array.ml
   sorting and Stdlib's Array.stable_sort: primitives as function values (eta-expanded),
   incr/decr, local mutual recursion over captured variables (nested too), caml_array_make,
   caml_array_blit (overlapping both ways), caml_string_compare. *)
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( / ) : int -> int -> int = "%divint"
external ( = ) : int -> int -> bool = "%equal"
external ( < ) : int -> int -> bool = "%lessthan"
external ( > ) : int -> int -> bool = "%greaterthan"
external ( <= ) : int -> int -> bool = "%lessequal"
external ( >= ) : int -> int -> bool = "%greaterequal"
external ( || ) : bool -> bool -> bool = "%sequor"
external ( && ) : bool -> bool -> bool = "%sequand"
external not : bool -> bool = "%boolnot"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
external ( := ) : 'a ref -> 'a -> unit = "%setfield0"
external incr : int ref -> unit = "%incr"
external decr : int ref -> unit = "%decr"
external length : 'a array -> int = "%array_length"
external get : 'a array -> int -> 'a = "%array_safe_get"
external set : 'a array -> int -> 'a -> unit = "%array_safe_set"
external unsafe_get : 'a array -> int -> 'a = "%array_unsafe_get"
external unsafe_set : 'a array -> int -> 'a -> unit = "%array_unsafe_set"
external make : int -> 'a -> 'a array = "caml_array_make"
external unsafe_blit : 'a array -> int -> 'a array -> int -> int -> unit = "caml_array_blit"
external string_length : string -> int = "%string_length"
external string_get : string -> int -> char = "%string_safe_get"
external string_compare : string -> string -> int = "caml_string_compare"
external code : char -> int = "%identity"

let rec list_length (l : int list) : int = match l with [] -> 0 | _ :: r -> 1 + list_length r
let rec slist_length (l : string list) : int = match l with [] -> 0 | _ :: r -> 1 + slist_length r
let of_list (l : int list) : int array =
  let a = make (list_length l) 0 in
  let r = ref l in
  for i = 0 to length a - 1 do
    (match !r with [] -> () | x :: t -> set a i x; r := t)
  done;
  a
let of_slist (l : string list) : string array =
  let a = make (slist_length l) "" in
  let r = ref l in
  for i = 0 to length a - 1 do
    (match !r with [] -> () | x :: t -> set a i x; r := t)
  done;
  a
let to_list (a : int array) : int list =
  let acc = ref [] in
  for i = length a - 1 downto 0 do acc := get a i :: !acc done;
  !acc
let to_slist (a : string array) : string list =
  let acc = ref [] in
  for i = length a - 1 downto 0 do acc := get a i :: !acc done;
  !acc

(* primitives as function values *)
let apply_len ~(length : 'a -> int) (t : 'a) : int = length t
let apply_get ~(get : 'a -> int -> 'b) (t : 'a) (i : int) : 'b = get t i
let len_arr (l : int list) : int = apply_len ~length (of_list l)
let len_str (s : string) : int = apply_len ~length:string_length s
let get_arr (l : int list) (i : int) : int = apply_get ~get (of_list l) i
let get_arr_unsafe (l : int list) (i : int) : int = apply_get ~get:unsafe_get (of_list l) (if i < list_length l then i else 0)
let get_str (s : string) (i : int) : int = code (apply_get ~get:string_get s i)
let set_via (f : int array -> int -> int -> unit) (l : int list) (i : int) : int list =
  let a = of_list l in f a i 9; to_list a
let set_arr (l : int list) (i : int) : int list = set_via set l i
let set_arr_unsafe (l : int list) (i : int) : int list = set_via unsafe_set l (if i < list_length l then i else 0)
let cmp_via (compare : string -> string -> int) (a : string) (b : string) : int = compare a b
let cmp_str (a : string) (b : string) : int = cmp_via string_compare a b
let cmp_direct (a : string) (b : string) : int = string_compare a b
let pick (b : bool) = if b then string_compare else (fun x y -> string_compare y x)
let cmp_pick (b : bool) (x : string) (y : string) : int = (pick b) x y

(* incr / decr *)
let count_down (n : int) : int * int =
  let i = ref n and steps = ref 0 in
  while !i > 0 do decr i; incr steps done;
  (!i, !steps)
let incr_wrap (n : int) : int = let r = ref n in incr r; !r
let decr_wrap (n : int) : int = let r = ref n in decr r; !r

(* local mutual recursion over captured variables *)
let parity (k : int) (n : int) : bool * int =
  let calls = ref 0 in
  let rec even m = incr calls; if m = 0 then true else odd (m - 1)
  and odd m = incr calls; if m = 0 then false else if m = k then true else even (m - 1) in
  let r = even n in
  (r, !calls)
(* the shape of dual_pivot_partition: loop/cont over an array with a nested local function *)
let partition (l : int list) (pivot : int) : int list * int * int =
  let arr = of_list l in
  let swap i j = let t = get arr i in set arr i (get arr j); set arr j t in
  let rec loop lo p hi =
    let pv = get arr p in
    if pv < pivot then (swap p lo; cont (lo + 1) (p + 1) hi)
    else if pv > pivot then (
      let rec scan r = if r > p && get arr r > pivot then scan (r - 1) else r in
      let hi = scan hi in
      swap hi p;
      cont lo p (hi - 1))
    else cont lo (p + 1) hi
  and cont lo p hi = if p > hi then lo, hi else loop lo p hi in
  let lo, hi = cont 0 0 (length arr - 1) in
  (to_list arr, lo, hi)
(* a function-valued capture and an evaluation-order trace *)
let mutual_fn (f : int -> int) (n : int) : int list =
  let log = ref [] in
  let rec a m = log := f m :: !log; if m <= 0 then () else b (m - 1)
  and b m = log := (0 - m) :: !log; if m <= 0 then () else a (m - 2) in
  a n;
  !log
let mutual_double (n : int) : int list = mutual_fn (fun x -> x * 2) n
(* three functions, one capturing more than the others *)
let three (x : int) (n : int) : int =
  let rec f m = if m <= 0 then 0 else 1 + g (m - 1)
  and g m = if m <= 0 then x else h (m - 1)
  and h m = if m <= 0 then 100 else f (m - 1) + x in
  f n

(* a local function calling another one that captures (Base's binary_search_segmented
   is_left/is_right): the caller is lifted over the callee's captured variables too *)
let first_right (k : int) (l : int list) : int option * int option =
  let is_left x = x < k in
  let is_right x = not (is_left x) in
  let rec find (p : int -> bool) (l : int list) (i : int) = match l with [] -> None | x :: r -> if p x then Some i else find p r (i + 1) in
  (find is_right l 0, find (fun x -> is_right (x + 1)) l 0)

(* formerly a rejection program: a lambda calling a capturing local function is
   lifted over that function's captured variable *)
let use ~(g : int -> int) : int = g 1
let via_lambda (x : int) : int =
  let k z = z + x in
  use ~g:(fun d -> k d)

(* caml_array_make and caml_array_blit (with Stdlib's checks around the unsafe blit) *)
let make_list (n : int) (x : int) : int list = to_list (make n x)
let blit a1 ofs1 a2 ofs2 len =
  if len < 0 || ofs1 < 0 || ofs1 > length a1 - len
             || ofs2 < 0 || ofs2 > length a2 - len
  then invalid_arg "Array.blit"
  else unsafe_blit a1 ofs1 a2 ofs2 len
let blit_self (l : int list) (o1 : int) (o2 : int) (n : int) : int list =
  let a = of_list l in blit a o1 a o2 n; to_list a
let blit_other (l : int list) (m : int list) (o1 : int) (o2 : int) (n : int) : int list * int list =
  let a = of_list l and b = of_list m in blit a o1 b o2 n; (to_list a, to_list b)
let blit_str (l : string list) (o1 : int) (o2 : int) (n : int) : string list =
  let a = of_slist l in blit a o1 a o2 n; to_slist a

(* a string insertion sort and a binary search through function values *)
let isort ~(compare : 'a -> 'a -> int) (a : 'a array) : unit =
  for i = 1 to length a - 1 do
    let v = get a i in
    let j = ref (i - 1) in
    while !j >= 0 && compare (get a !j) v > 0 do
      set a (!j + 1) (get a !j); decr j
    done;
    set a (!j + 1) v
  done
let sort_strings (l : string list) : string list = let a = of_slist l in isort ~compare:string_compare a; to_slist a
let bsearch ~(get : 'a -> int -> 'b) ~(length : 'a -> int) ~(compare : 'b -> 'c -> int) (t : 'a) (v : 'c) : int option =
  let rec go lo hi = if lo >= hi then (if lo < length t && compare (get t lo) v = 0 then Some lo else None)
    else (let mid = lo + (hi - lo) / 2 in if compare (get t mid) v < 0 then go (mid + 1) hi else go lo mid) in
  go 0 (length t)
let find_string (l : string list) (s : string) : int option =
  bsearch ~get ~length ~compare:string_compare (of_slist (sort_strings l)) s
let find_char (s : string) (c : int) : int option =
  bsearch ~get:string_get ~length:string_length ~compare:(fun (x : char) y -> code x - y) s c

(* lhl-case: len_arr [[]]
*)
(* lhl-case: len_arr [[1,2,3]]
*)
(* lhl-case: len_str [{"str":"abcd"}]
*)
(* lhl-case: get_arr [[5,6,7], 2]
*)
(* lhl-case: get_arr [[5,6,7], 3]
*)
(* lhl-case: get_arr [[5,6,7], -1]
*)
(* lhl-case: get_arr_unsafe [[5,6,7], 1]
*)
(* lhl-case: get_str [{"str":"a\u00ffc"}, 1]
*)
(* lhl-case: get_str [{"str":"abc"}, 3]
*)
(* lhl-case: set_arr [[1,2,3], 0]
*)
(* lhl-case: set_arr [[1,2,3], 3]
*)
(* lhl-case: set_arr_unsafe [[1,2,3], 2]
*)
(* lhl-case: cmp_str [{"str":""}, {"str":""}]
*)
(* lhl-case: cmp_str [{"str":""}, {"str":"a"}]
*)
(* lhl-case: cmp_str [{"str":"b"}, {"str":"a"}]
*)
(* lhl-case: cmp_str [{"str":"ab"}, {"str":"a"}]
*)
(* lhl-case: cmp_str [{"str":"a\u00ff"}, {"str":"a\u0001"}]
*)
(* lhl-case: cmp_str [{"str":"abc"}, {"str":"abd"}]
*)
(* lhl-case: cmp_str [{"str":"abc"}, {"str":"abc"}]
*)
(* lhl-case: cmp_str [{"str":"\u0000"}, {"str":""}]
*)
(* lhl-case: cmp_direct [{"str":"zz"}, {"str":"zza"}]
*)
(* lhl-case: cmp_direct [{"str":"\u0080"}, {"str":"\u007f"}]
*)
(* lhl-case: cmp_pick [true, {"str":"a"}, {"str":"b"}]
*)
(* lhl-case: cmp_pick [false, {"str":"a"}, {"str":"b"}]
*)
(* lhl-case: count_down [5]
*)
(* lhl-case: count_down [0]
*)
(* lhl-case: count_down [-3]
*)
(* lhl-case: incr_wrap [4611686018427387903]
*)
(* lhl-case: decr_wrap [-4611686018427387904]
*)
(* lhl-case: incr_wrap [-1]
*)
(* lhl-case: parity [-1, 0]
*)
(* lhl-case: parity [-1, 7]
*)
(* lhl-case: parity [-1, 10]
*)
(* lhl-case: parity [3, 10]
*)
(* lhl-case: partition [[], 5]
*)
(* lhl-case: partition [[5], 5]
*)
(* lhl-case: partition [[9,1,5,7,3,5,2,8], 5]
*)
(* lhl-case: partition [[9,8,7,6], 5]
*)
(* lhl-case: partition [[1,2,3,4], 5]
*)
(* lhl-case: partition [[6,6,1,6,1], 5]
*)
(* lhl-case: mutual_double [0]
*)
(* lhl-case: mutual_double [5]
*)
(* lhl-case: mutual_double [-2]
*)
(* lhl-case: three [7, 0]
*)
(* lhl-case: three [7, 1]
*)
(* lhl-case: three [7, 2]
*)
(* lhl-case: three [7, 3]
*)
(* lhl-case: three [7, 10]
*)
(* lhl-case: first_right [3, [1,2,3,4]]
*)
(* lhl-case: first_right [0, [1,2]]
*)
(* lhl-case: first_right [9, [1,2]]
*)
(* lhl-case: via_lambda [41]
*)
(* lhl-case: make_list [3, 4]
*)
(* lhl-case: make_list [0, 4]
*)
(* lhl-case: make_list [-1, 4]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 0, 2, 3]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 2, 0, 3]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 1, 2, 4]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 2, 1, 4]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 3, 3, 3]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 6, 0, 0]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 4, 0, 3]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], 0, 0, -1]
*)
(* lhl-case: blit_self [[1,2,3,4,5,6], -1, 0, 1]
*)
(* lhl-case: blit_other [[1,2,3], [7,8,9,10], 0, 1, 3]
*)
(* lhl-case: blit_other [[1,2,3], [7,8,9,10], 1, 3, 2]
*)
(* lhl-case: blit_other [[1,2,3], [7,8,9,10], 1, 0, 0]
*)
(* lhl-case: blit_str [[{"str":"a"},{"str":"bb"},{"str":"c"}], 0, 1, 2]
*)
(* lhl-case: sort_strings [[]]
*)
(* lhl-case: sort_strings [[{"str":"pear"},{"str":"apple"},{"str":""},{"str":"app"},{"str":"\u00e9"},{"str":"Z"},{"str":"apple"}]]
*)
(* lhl-case: find_string [[{"str":"pear"},{"str":"apple"},{"str":"fig"}], {"str":"fig"}]
*)
(* lhl-case: find_string [[{"str":"pear"},{"str":"apple"},{"str":"fig"}], {"str":"figs"}]
*)
(* lhl-case: find_string [[], {"str":""}]
*)
(* lhl-case: find_char [{"str":"abcdefgh"}, 102]
*)
(* lhl-case: find_char [{"str":"abcdefgh"}, 105]
*)
(* lhl-case: find_char [{"str":"aabbbcc"}, 98]
*)
