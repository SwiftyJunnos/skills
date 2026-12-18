(* expect-reject: identifier
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let r = 1 + 2
let f (x : int) : int = x + r
