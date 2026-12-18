(* expect-reject: record update
*)
(* lhl-extended
*)
type r = { a : int; b : int }
let f (x : r) : r = { x with a = 1 }
