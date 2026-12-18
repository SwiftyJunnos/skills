(* expect-reject: decimal integer literal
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
(* lhl-sort
*)
external to_int : int32 -> int = "%int32_to_int"
external ( + ) : int -> int -> int = "%addint"
let g (a : int) : int = a + to_int 5l
