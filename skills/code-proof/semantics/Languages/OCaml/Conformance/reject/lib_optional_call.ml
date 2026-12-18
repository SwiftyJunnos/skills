(* expect-reject: optional or omitted argument
*)
(* lhl-slice: g
*)
(* lhl-lib:
*)
let f ?(x = 0) (y : int) : int = x + y
let g (y : int) : int = f ~x:1 y
