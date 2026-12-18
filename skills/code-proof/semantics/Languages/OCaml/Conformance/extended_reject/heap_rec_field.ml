(* expect-reject: recursive value field
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
type n = { mutable v : int; mutable next : n }
let g (x : int) : int = x + 1
let f (x : int) : int = let rec t = { v = g x; next = t } in t.v
