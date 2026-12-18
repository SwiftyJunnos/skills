(* expect-reject: unspecified evaluation order
*)
exception A
exception B
let a () : int = raise A
let b () : int = raise B
let f () : int = a () + b ()
