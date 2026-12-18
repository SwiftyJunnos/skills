(* expect-reject: parallel let
*)
let f (x : int) : int = let a = x and b = x+1 in a+b
