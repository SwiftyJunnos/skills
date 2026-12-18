(* expect-reject: type outside slice
*)
let f (x : int) (y : int) : int = x+y
let g (x : int) = f x
