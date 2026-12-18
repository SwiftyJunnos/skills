(* expect-reject: Ppat_open
*)
let f (x : int option) : int = match x with Option.(None) -> 0 | Some y -> y
