(* expect-reject: primitive %string_unsafe_set
*)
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
external uset : string -> int -> char -> unit = "%string_unsafe_set"
let f (s : string) : unit = uset s 0 (Char.chr 97)
