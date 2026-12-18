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
(* --strings (Base's string.ml): strings as byte sequences, chars, Bytes buffers, mutable
   arrays, while and for loops; the shapes of Base's String.Search_pattern (a KMP failure
   table in an int array, a while loop over refs, Bytes.create + blit + unsafe_to_string). *)
external length : string -> int = "%string_length"
external get : string -> int -> char = "%string_safe_get"
external unsafe_get : string -> int -> char = "%string_unsafe_get"
external bytes_create : int -> bytes = "caml_create_bytes"
external bytes_length : bytes -> int = "%bytes_length"
external bytes_get : bytes -> int -> char = "%bytes_safe_get"
external bytes_set : bytes -> int -> char -> unit = "%bytes_safe_set"
external bytes_unsafe_set : bytes -> int -> char -> unit = "%bytes_unsafe_set"
external bytes_unsafe_get : bytes -> int -> char = "%bytes_unsafe_get"
external unsafe_to_string : no_mutation:bytes -> string = "%bytes_to_string"
external unsafe_blit_string : src:string -> src_pos:int -> dst:bytes -> dst_pos:int -> len:int -> unit = "caml_blit_string"
external make_vect : int -> 'a -> 'a array = "caml_make_vect"
external array_length : 'a array -> int = "%array_length"
external array_unsafe_get : 'a array -> int -> 'a = "%array_unsafe_get"
external array_unsafe_set : 'a array -> int -> 'a -> unit = "%array_unsafe_set"
external array_get : 'a array -> int -> 'a = "%array_safe_get"
external array_set : 'a array -> int -> 'a -> unit = "%array_safe_set"
external char_code : char -> int = "%identity"
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( = ) : 'a -> 'a -> bool = "%equal"
external ( < ) : int -> int -> bool = "%lessthan"
external ( > ) : int -> int -> bool = "%greaterthan"
external ( >= ) : int -> int -> bool = "%greaterequal"
external ( && ) : bool -> bool -> bool = "%sequand"
external not : bool -> bool = "%boolnot"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
external ( := ) : 'a ref -> 'a -> unit = "%setfield0"

let log = ref []
let note (x : int) = log := x :: !log

(* string literals of any bytes, length, safe and unsafe reads *)
let lit (u : unit) : string = ignore u; "a\"b\\c\n\t\r\b\000\255\127 z"
let len (s : string) : int = length s
let at (s : string) (i : int) : char = get s i
let at_code (s : string) (i : int) : int = char_code (get s i)
let uat (s : string) (i : int) : char = if i >= 0 && i < length s then unsafe_get s i else 'x'
let same (a : string) (b : string) : bool = a = b
let same_char (a : char) (b : char) : bool = a = b
let echo (s : string) : string = s
let pair (s : string) (c : char) : string * char = (s, c)

(* char constants and ranges (the typer's or-patterns of constants) *)
let lower (c : char) : char =
  match c with
  | 'A' .. 'Z' -> (match c with 'A' -> 'a' | 'B' -> 'b' | 'Z' -> 'z' | _ -> '?')
  | _ -> c
let is_ws (c : char) : bool = match c with ' ' | '\t' | '\n' | '\r' | '\011' | '\012' -> true | _ -> false
let classify (c : char) : int = match c with '0' .. '9' -> 0 | 'a' .. 'z' -> 1 | '\128' .. '\255' -> 2 | _ -> 3

(* while loops over refs *)
let count_while (n : int) : int =
  let i = ref 0 in let acc = ref 0 in
  while !i < n do acc := !acc + !i; i := !i + 1 done;
  !acc
let count_char (s : string) (c : char) : int =
  let i = ref 0 in let k = ref 0 in
  while !i < length s do
    (if get s !i = c then k := !k + 1);
    i := !i + 1
  done;
  !k
(* the condition is evaluated before each iteration, also the last *)
let while_order (n : int) : int list =
  log := [];
  let i = ref 0 in
  while (note 0; !i < n) do note 1; i := !i + 1 done;
  !log

(* for loops: bounds evaluated once, lo then hi; empty ranges; downto; the index *)
let for_sum (lo : int) (hi : int) : int =
  let acc = ref 0 in
  for i = lo to hi do acc := !acc + i done;
  !acc
let for_down (hi : int) (lo : int) : int list =
  let acc = ref [] in
  for i = hi downto lo do acc := i :: !acc done;
  !acc
let for_order (n : int) : int list =
  log := [];
  for i = (note 10; 0) to (note 20; n) do note i done;
  !log
let for_anon (n : int) : int =
  let k = ref 0 in
  for _ = 1 to n do k := !k + 2 done;
  !k
let for_max (u : unit) : int =
  ignore u;
  let k = ref 0 in
  for i = max_int - 2 to max_int do k := !k + (i - (max_int - 3)) done;
  !k
let for_raise (n : int) : int =
  let k = ref 0 in
  for i = 0 to n do (if i = 3 then raise Exit); k := !k + 1 done;
  !k

(* Bytes buffers *)
let rev (s : string) : string =
  let n = length s in
  let b = bytes_create n in
  for i = 0 to n - 1 do bytes_unsafe_set b i (unsafe_get s (n - 1 - i)) done;
  unsafe_to_string ~no_mutation:b
let concat (a : string) (b : string) : string =
  let la = length a and lb = length b in
  let d = bytes_create (la + lb) in
  unsafe_blit_string ~src:a ~src_pos:0 ~dst:d ~dst_pos:0 ~len:la;
  unsafe_blit_string ~src:b ~src_pos:0 ~dst:d ~dst_pos:la ~len:lb;
  unsafe_to_string ~no_mutation:d
(* labelled arguments in another order than the external's parameters *)
let shuffled (a : string) (k : int) : string =
  let d = bytes_create k in
  unsafe_blit_string ~len:k ~dst_pos:0 ~dst:d ~src_pos:(length a - k) ~src:a;
  unsafe_to_string ~no_mutation:d
let sub (s : string) (pos : int) (n : int) : string =
  if pos >= 0 && n >= 0 && pos + n < length s + 1 then (
    let d = bytes_create n in
    unsafe_blit_string ~src:s ~src_pos:pos ~dst:d ~dst_pos:0 ~len:n;
    unsafe_to_string ~no_mutation:d)
  else "<bad>"
let blit_order (s : string) : int list =
  log := [];
  let d = bytes_create 2 in
  unsafe_blit_string ~src:(note 1; s) ~src_pos:(note 2; 0) ~dst:(note 3; d) ~dst_pos:(note 4; 0) ~len:(note 5; 0);
  !log
let create_len (n : int) : int = bytes_length (bytes_create n)
let bytes_rw (n : int) (i : int) : char =
  let b = bytes_create n in
  bytes_set b i 'q';
  bytes_get b i
let bytes_overwrite (s : string) : string =
  let b = bytes_create (length s) in
  unsafe_blit_string ~src:s ~src_pos:0 ~dst:b ~dst_pos:0 ~len:(length s);
  (if length s > 0 then bytes_unsafe_set b 0 'Z');
  (if length s > 1 then bytes_set b (length s - 1) (bytes_unsafe_get b 0));
  unsafe_to_string ~no_mutation:b
let empty_buf (u : unit) : string = ignore u; unsafe_to_string ~no_mutation:(bytes_create 0)

(* arrays *)
let arr_basic (n : int) (x : int) : int list =
  let a = make_vect n x in
  (if n > 1 then array_unsafe_set a 1 (x + 1));
  (if n > 0 then array_set a (n - 1) 7);
  let acc = ref [] in
  for i = array_length a - 1 downto 0 do acc := array_unsafe_get a i :: !acc done;
  !acc
let arr_get (n : int) (i : int) : int = array_get (make_vect n 3) i
let arr_set (n : int) (i : int) : int = let a = make_vect n 3 in array_set a i 4; array_get a i
let arr_strings (n : int) (s : string) : string list =
  let a = make_vect n s in
  (if n > 0 then array_set a 0 "first");
  let acc = ref [] in
  for i = 0 to array_length a - 1 do acc := array_get a i :: !acc done;
  !acc
let arr_alias (x : int) : int =
  let a = make_vect 2 x in let b = a in array_set b 0 (x + 100); array_get a 0

(* the shape of Base's KMP: the failure table, then a search *)
let kmp_step (m : int) (c : char) (p : string) (tbl : int array) : int =
  let m = ref m in
  while !m > 0 && not (c = unsafe_get p !m) do m := array_unsafe_get tbl (!m - 1) done;
  if c = unsafe_get p !m then m := !m + 1;
  !m
let kmp_table (p : string) : int list =
  let n = length p in
  let tbl = make_vect n (-1) in
  if n > 0 then (
    array_unsafe_set tbl 0 0;
    let m = ref 0 in
    for i = 1 to n - 1 do
      m := kmp_step !m (unsafe_get p i) p tbl;
      array_unsafe_set tbl i !m
    done);
  let acc = ref [] in
  for i = n - 1 downto 0 do acc := array_get tbl i :: !acc done;
  !acc
let kmp_index (p : string) (t : string) : int =
  let n = length p in
  let tbl = make_vect n (-1) in
  if n > 0 then (
    array_unsafe_set tbl 0 0;
    let m = ref 0 in
    for i = 1 to n - 1 do m := kmp_step !m (unsafe_get p i) p tbl; array_unsafe_set tbl i !m done);
  let j = ref 0 in let m = ref 0 in
  while !j < length t && !m < n do m := kmp_step !m (unsafe_get t !j) p tbl; j := !j + 1 done;
  if !m = n then !j - n else -1

(* lhl-case: lit [{"unit":true}]
*)
(* lhl-case: len [{"str":""}]
*)
(* lhl-case: len [{"str":"abc\u0000\u00ff"}]
*)
(* lhl-case: at [{"str":"hello"}, 1]
*)
(* lhl-case: at [{"str":"hello"}, 5]
*)
(* lhl-case: at [{"str":"hello"}, -1]
*)
(* lhl-case: at_code [{"str":"a\u00e9"}, 1]
*)
(* lhl-case: uat [{"str":"hey"}, 2]
*)
(* lhl-case: uat [{"str":"hey"}, 3]
*)
(* lhl-case: same [{"str":"ab"}, {"str":"ab"}]
*)
(* lhl-case: same [{"str":"ab"}, {"str":"aB"}]
*)
(* lhl-case: same [{"str":""}, {"str":"\u0000"}]
*)
(* lhl-case: same_char [{"char":97}, {"char":97}]
*)
(* lhl-case: same_char [{"char":97}, {"char":65}]
*)
(* lhl-case: echo [{"str":"\"quoted\" \\ \n\t\r\b \u0001\u007f\u0080\u00ff '"}]
*)
(* lhl-case: pair [{"str":"x"}, {"char":0}]
*)
(* lhl-case: lower [{"char":65}]
*)
(* lhl-case: lower [{"char":90}]
*)
(* lhl-case: lower [{"char":77}]
*)
(* lhl-case: lower [{"char":109}]
*)
(* lhl-case: lower [{"char":255}]
*)
(* lhl-case: is_ws [{"char":32}]
*)
(* lhl-case: is_ws [{"char":11}]
*)
(* lhl-case: is_ws [{"char":12}]
*)
(* lhl-case: is_ws [{"char":13}]
*)
(* lhl-case: is_ws [{"char":97}]
*)
(* lhl-case: is_ws [{"char":0}]
*)
(* lhl-case: classify [{"char":48}]
*)
(* lhl-case: classify [{"char":57}]
*)
(* lhl-case: classify [{"char":122}]
*)
(* lhl-case: classify [{"char":128}]
*)
(* lhl-case: classify [{"char":255}]
*)
(* lhl-case: classify [{"char":127}]
*)
(* lhl-case: count_while [0]
*)
(* lhl-case: count_while [10]
*)
(* lhl-case: count_while [-3]
*)
(* lhl-case: count_char [{"str":"banana"}, {"char":97}]
*)
(* lhl-case: count_char [{"str":""}, {"char":97}]
*)
(* lhl-case: while_order [3]
*)
(* lhl-case: while_order [0]
*)
(* lhl-case: for_sum [1, 10]
*)
(* lhl-case: for_sum [5, 4]
*)
(* lhl-case: for_sum [-3, -3]
*)
(* lhl-case: for_down [3, 0]
*)
(* lhl-case: for_down [0, 3]
*)
(* lhl-case: for_order [2]
*)
(* lhl-case: for_order [-1]
*)
(* lhl-case: for_anon [4]
*)
(* lhl-case: for_max [{"unit":true}]
*)
(* lhl-case: for_raise [2]
*)
(* lhl-case: for_raise [5]
*)
(* lhl-case: rev [{"str":""}]
*)
(* lhl-case: rev [{"str":"abc\u00ff"}]
*)
(* lhl-case: concat [{"str":"foo"}, {"str":"bar"}]
*)
(* lhl-case: concat [{"str":""}, {"str":""}]
*)
(* lhl-case: shuffled [{"str":"abcdef"}, 2]
*)
(* lhl-case: shuffled [{"str":"abcdef"}, 0]
*)
(* lhl-case: sub [{"str":"abcdef"}, 2, 3]
*)
(* lhl-case: sub [{"str":"abcdef"}, 6, 0]
*)
(* lhl-case: sub [{"str":"abcdef"}, 4, 3]
*)
(* lhl-case: blit_order [{"str":"ab"}]
*)
(* lhl-case: create_len [0]
*)
(* lhl-case: create_len [17]
*)
(* lhl-case: create_len [-1]
*)
(* lhl-case: create_len [144115188075855864]
*)
(* lhl-case: bytes_rw [3, 2]
*)
(* lhl-case: bytes_rw [3, 3]
*)
(* lhl-case: bytes_rw [3, -1]
*)
(* lhl-case: bytes_overwrite [{"str":"hello"}]
*)
(* lhl-case: bytes_overwrite [{"str":"h"}]
*)
(* lhl-case: bytes_overwrite [{"str":""}]
*)
(* lhl-case: empty_buf [{"unit":true}]
*)
(* lhl-case: arr_basic [4, 10]
*)
(* lhl-case: arr_basic [1, 10]
*)
(* lhl-case: arr_basic [0, 10]
*)
(* lhl-case: arr_basic [-1, 10]
*)
(* lhl-case: arr_basic [18014398509481984, 1]
*)
(* lhl-case: arr_get [3, 2]
*)
(* lhl-case: arr_get [3, 3]
*)
(* lhl-case: arr_get [0, 0]
*)
(* lhl-case: arr_set [2, -1]
*)
(* lhl-case: arr_set [2, 1]
*)
(* lhl-case: arr_strings [3, {"str":"s"}]
*)
(* lhl-case: arr_alias [5]
*)
(* lhl-case: kmp_table [{"str":""}]
*)
(* lhl-case: kmp_table [{"str":"aabaaab"}]
*)
(* lhl-case: kmp_table [{"str":"abcabcabd"}]
*)
(* lhl-case: kmp_index [{"str":"aab"}, {"str":"aaaab"}]
*)
(* lhl-case: kmp_index [{"str":""}, {"str":"x"}]
*)
(* lhl-case: kmp_index [{"str":"abd"}, {"str":"abcabd"}]
*)
(* lhl-case: kmp_index [{"str":"zz"}, {"str":"abcabd"}]
*)
