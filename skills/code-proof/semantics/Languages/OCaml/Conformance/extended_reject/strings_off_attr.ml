(* expect-reject: attributes nontail
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let g (x : int) : int = x + 1
let f (x : int) : int = g x [@nontail]
