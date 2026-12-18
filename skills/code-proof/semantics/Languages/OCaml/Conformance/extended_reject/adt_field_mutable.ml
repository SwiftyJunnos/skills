(* expect-reject: type declaration outside slice
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
type r = { mutable a : int; b : int }
let f (x : int) : int = let r = { a = x; b = x } in r.a
