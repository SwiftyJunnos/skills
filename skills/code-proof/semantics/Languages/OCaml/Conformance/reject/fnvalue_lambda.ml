(* expect-reject: type outside slice
*)
let ap (f : int -> int) (x : int) : int = f x
let h (x : int) : int = ap (fun y -> y + 1) x
