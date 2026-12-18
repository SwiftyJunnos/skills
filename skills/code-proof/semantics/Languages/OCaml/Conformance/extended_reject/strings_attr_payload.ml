(* expect-reject: attributes local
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
let g (x : int) : int = x + 1
let f (x : int) : int = (g [@local always]) x
