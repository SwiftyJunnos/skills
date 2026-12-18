(* expect-reject: primitive %int32_to_int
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
external add : int32 -> int32 -> int32 = "%int32_add"
external of_int : int -> int32 = "%int32_of_int"
external to_int : int32 -> int = "%int32_to_int"
let g (a : int) : int = to_int (add (of_int a) (of_int a))
