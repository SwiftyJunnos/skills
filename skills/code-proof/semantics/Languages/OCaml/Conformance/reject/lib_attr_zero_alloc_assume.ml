(* expect-reject: attributes
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let[@zero_alloc assume] f (x : int) : int = x
