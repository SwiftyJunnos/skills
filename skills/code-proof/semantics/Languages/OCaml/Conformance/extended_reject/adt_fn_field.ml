(* expect-reject: function value
*)
(* lhl-extended
*)
(* lhl-adt
*)
type t = E | F of (int -> int)
let inc (x : int) : int = x + 1
let f (x : int) : int = match F inc with E -> 0 | F g -> g x
