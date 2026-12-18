(* expect-reject: type declaration outside slice
*)
(* lhl-extended
*)
type t = A of int | B
let f () : int = 1
