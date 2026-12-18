(* expect-reject: inline record bound as a whole
*)
(* lhl-extended
*)
(* lhl-adt
*)
type t = E | L of { k : int; d : int }
let g = function E -> 0 | L r -> r.k
let f (x : int) : int = g (L { k = x; d = x })
