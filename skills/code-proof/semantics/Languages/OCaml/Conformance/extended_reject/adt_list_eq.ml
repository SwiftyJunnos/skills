(* expect-reject: equality type
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
type t = E | L of int
let f (x : int) : bool = [ L x ] = [ L 1 ]
