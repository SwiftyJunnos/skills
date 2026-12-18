(* expect-reject: type outside slice
*)
(* lhl-slice: g
*)
(* lhl-lib:
*)
let f ~(a : int) (b : int) : int = a - b
let app (h : a:int -> int -> int) (x : int) : int = h ~a:x x
let g (y : int) : int = app f y
