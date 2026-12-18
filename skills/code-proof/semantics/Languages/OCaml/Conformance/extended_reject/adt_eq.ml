(* expect-reject: equality type
*)
(* lhl-extended
*)
(* lhl-adt
*)
type t = E | L of { k : int }
let f (x : int) : bool = L { k = x } = L { k = 1 }
