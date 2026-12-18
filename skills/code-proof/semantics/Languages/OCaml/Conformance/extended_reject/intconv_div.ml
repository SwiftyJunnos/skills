(* expect-reject: primitive %int32_div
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
(* lhl-intconv
*)
external div : int32 -> int32 -> int32 = "%int32_div"
external of_int : int -> int32 = "%int32_of_int"
external to_int : int32 -> int = "%int32_to_int"
let g (a : int) : int = to_int (div (of_int a) (of_int 3))
