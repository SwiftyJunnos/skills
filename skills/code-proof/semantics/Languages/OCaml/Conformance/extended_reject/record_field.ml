(* expect-reject: Texp_field
*)
(* lhl-extended
*)
type r = { a : int; b : int }
let f (x : r) : int = x.a
