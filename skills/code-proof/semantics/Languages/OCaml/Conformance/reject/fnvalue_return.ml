(* expect-reject: type outside slice
*)
let k (a : int) (b : int) : int = a - b
let ret (f : int -> int -> int) : int -> int -> int = f
