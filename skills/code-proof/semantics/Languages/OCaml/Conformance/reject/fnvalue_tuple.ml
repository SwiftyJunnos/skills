(* expect-reject: type outside slice
*)
let k (a : int) (b : int) : int = a - b
let h (x : int) : int = let t = (k, x) in match t with (_, y) -> y
