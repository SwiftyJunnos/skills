(* expect-reject: function value result type
*)
let ap f (x : int) : int = let _ = f x in 0
let id (x : int) : int = x
let h (x : int) : int = ap id x
