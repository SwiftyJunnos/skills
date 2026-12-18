(* expect-reject: ordering type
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
external lt : int32 * int32 -> int32 * int32 -> bool = "%lessthan"
external of_int : int -> int32 = "%int32_of_int"
let g (a : int) : bool = lt (of_int a, of_int a) (of_int 1, of_int 2)
