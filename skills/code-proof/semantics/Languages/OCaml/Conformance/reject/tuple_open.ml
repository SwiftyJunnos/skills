(* expect-reject: Open
*)
let f (x : int * int) : int = let (a, ..) = x in a
