(* expect-reject: type declaration outside slice
*)
(* lhl-extended
*)
type r = { mutable a : int; b : int }
let f (x : int) : int = let v = { a = x; b = x } in v.b
