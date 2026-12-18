(* expect-reject: mutable record update
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
type c = { mutable v : int; tag : int }
let f (x : int) : int = let a = { v = x; tag = 1 } in let b = { a with v = 2 } in b.v + a.v
