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
(* lhl-intconv
*)
(* --intconv: Bytes.unsafe_to_string of a buffer with unwritten bytes (Base's String.filter,
   string.ml:951-974, copied: it converts its partly written buffer, then keeps the written
   prefix). The unwritten bytes' contents are unspecified (the interpreter's junk bytes); every
   case's outcome reads only written bytes. *)
external length : string -> int = "%string_length"
external get : string -> int -> char = "%string_safe_get"
external create : int -> bytes = "caml_create_bytes"
external set : bytes -> int -> char -> unit = "%bytes_safe_set"
external blit_string : string -> int -> bytes -> int -> int -> unit = "caml_blit_string"
external unsafe_to_string : bytes -> string = "%bytes_to_string"
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( < ) : int -> int -> bool = "%lessthan"
external ( = ) : int -> int -> bool = "%equal"
external ( && ) : bool -> bool -> bool = "%sequand"
external ( <> ) : char -> char -> bool = "%notequal"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
external ( := ) : 'a ref -> 'a -> unit = "%setfield0"
external incr : int ref -> unit = "%incr"
let sub (s : string) (pos : int) (len : int) : string =
  let b = create len in blit_string s pos b 0 len; unsafe_to_string b
let filter (t : string) (f : char -> bool) : string =
  let n = length t in
  let i = ref 0 in
  while !i < n && f (get t !i) do
    incr i
  done;
  if !i = n
  then t
  else (
    let out = create (n - 1) in
    blit_string t 0 out 0 !i;
    let out_pos = ref !i in
    incr i;
    while !i < n do
      let c = get t !i in
      if f c
      then (
        set out !out_pos c;
        incr out_pos);
      incr i
    done;
    let out = unsafe_to_string out in
    if !out_pos = n - 1 then out else sub out 0 !out_pos)
let not_underscore (c : char) : bool = c <> '_'
let drop_underscores (s : string) : string = filter s not_underscore
let prefix_of_partial (n : int) (k : int) : string =
  let b = create n in
  let i = ref 0 in
  while !i < k do set b !i 'a'; incr i done;
  sub (unsafe_to_string b) 0 k
(* lhl-case: drop_underscores [{"str": ""}]
*)
(* lhl-case: drop_underscores [{"str": "_"}]
*)
(* lhl-case: drop_underscores [{"str": "a"}]
*)
(* lhl-case: drop_underscores [{"str": "a_"}]
*)
(* lhl-case: drop_underscores [{"str": "_a"}]
*)
(* lhl-case: drop_underscores [{"str": "__"}]
*)
(* lhl-case: drop_underscores [{"str": "1_000_000"}]
*)
(* lhl-case: drop_underscores [{"str": "0x_f_f"}]
*)
(* lhl-case: drop_underscores [{"str": "abc"}]
*)
(* lhl-case: drop_underscores [{"str": "a_b_c_"}]
*)
(* lhl-case: drop_underscores [{"str": "____x"}]
*)
(* lhl-case: drop_underscores [{"str": "x____"}]
*)
(* lhl-case: drop_underscores [{"str": "b_b____ab"}]
*)
(* lhl-case: drop_underscores [{"str": "a_aaabbab_a_"}]
*)
(* lhl-case: drop_underscores [{"str": "a_a"}]
*)
(* lhl-case: drop_underscores [{"str": "babaaa"}]
*)
(* lhl-case: drop_underscores [{"str": "_baaaaaaa"}]
*)
(* lhl-case: drop_underscores [{"str": "bb"}]
*)
(* lhl-case: drop_underscores [{"str": "___"}]
*)
(* lhl-case: drop_underscores [{"str": "a_a"}]
*)
(* lhl-case: drop_underscores [{"str": "babbaa"}]
*)
(* lhl-case: drop_underscores [{"str": "abb_"}]
*)
(* lhl-case: drop_underscores [{"str": "a___babbb"}]
*)
(* lhl-case: drop_underscores [{"str": "_babb_a"}]
*)
(* lhl-case: drop_underscores [{"str": ""}]
*)
(* lhl-case: drop_underscores [{"str": "a_bb"}]
*)
(* lhl-case: drop_underscores [{"str": ""}]
*)
(* lhl-case: drop_underscores [{"str": "bbb_aba_"}]
*)
(* lhl-case: drop_underscores [{"str": "_a"}]
*)
(* lhl-case: drop_underscores [{"str": "a"}]
*)
(* lhl-case: drop_underscores [{"str": "b_b_bba"}]
*)
(* lhl-case: drop_underscores [{"str": "_bbabaab_"}]
*)
(* lhl-case: prefix_of_partial [0, 0]
*)
(* lhl-case: prefix_of_partial [1, 0]
*)
(* lhl-case: prefix_of_partial [1, 1]
*)
(* lhl-case: prefix_of_partial [5, 2]
*)
(* lhl-case: prefix_of_partial [8, 8]
*)
(* lhl-case: prefix_of_partial [10, 3]
*)
