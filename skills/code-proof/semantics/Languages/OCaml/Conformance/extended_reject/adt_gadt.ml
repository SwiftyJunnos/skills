(* expect-reject: parameterised type
*)
(* lhl-extended
*)
(* lhl-adt
*)
type _ t = I : int -> int t | B : bool -> bool t
let f (x : int) : int = x
