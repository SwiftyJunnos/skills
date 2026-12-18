(* expect-reject: equality type
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let eq (a : 'a) (b : 'a) : bool = a = b
let f (x : int) (y : int) : bool = eq x y
