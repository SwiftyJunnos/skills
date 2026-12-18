(* expect-reject: type outside slice
*)
let f (x : int) : int = let g (y : int) : int = y + 1 in g x
