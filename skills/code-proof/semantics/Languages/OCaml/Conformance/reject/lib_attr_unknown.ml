(* expect-reject: attributes
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let[@zero_alloc custom] f (x : int) : int = x
