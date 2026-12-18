(* expect-reject: mutable record pattern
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
let f (x : int) : int = match { v = x; tag = 1 } with { v; _ } -> v
