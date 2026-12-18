(* expect-reject: duplicate top-level name
*)
let f (x : int) : int = x
let g (x : int) : int = f x
let f (x : int) : int = x + 1
