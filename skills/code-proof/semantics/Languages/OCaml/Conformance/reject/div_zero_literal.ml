(* expect-reject: unspecified evaluation order
*)
exception A
let a (x : int) : int = raise (A) + x
let f (x : int) : int = x / 0 + a x
