(* expect-reject: array literal outside an %identity conversion of a top-level table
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
external length : int array -> int = "%array_length"
let g (a : int) : int = length [| a |]
