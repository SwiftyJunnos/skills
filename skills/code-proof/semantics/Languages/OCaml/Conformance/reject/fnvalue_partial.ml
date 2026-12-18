(* expect-reject: type outside slice
*)
let k (a : int) (b : int) (c : int) : int = a - b - c
let ap (f : int -> int) (x : int) : int = f x
let h (x : int) : int = ap (k 1 2) x
