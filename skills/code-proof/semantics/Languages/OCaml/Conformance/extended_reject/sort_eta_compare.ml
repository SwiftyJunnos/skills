(* expect-reject: primitive as a function value: %compare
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
external compare : int -> int -> int = "%compare"
let app (f : int -> int -> int) (a : int) (b : int) : int = f a b
let g (a : int) (b : int) : int = app compare a b
