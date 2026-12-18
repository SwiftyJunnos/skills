(* expect-reject: compiler check
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let[@inline 3] f (x : int) : int = x
