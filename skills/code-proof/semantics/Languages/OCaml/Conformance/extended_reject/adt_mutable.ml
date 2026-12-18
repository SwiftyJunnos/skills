(* expect-reject: type declaration outside slice
*)
(* lhl-extended
*)
(* lhl-adt
*)
type t = E | L of { mutable k : int }
let f (x : int) : int = x
