(* expect-reject: equality type
*)
(* lhl-extended
*)
let eqv x y = x = y
let h (x : int) : bool = eqv x x
