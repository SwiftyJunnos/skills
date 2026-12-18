(* expect-reject: simultaneous let
*)
(* lhl-extended
*)
let f (x : int) : int = let a = x and b = x + 1 in a + b
