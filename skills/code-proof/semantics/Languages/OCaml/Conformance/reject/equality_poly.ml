(* expect-reject: equality type
*)
let eqv x y = x = y
let h (x : int) : bool = eqv x x
