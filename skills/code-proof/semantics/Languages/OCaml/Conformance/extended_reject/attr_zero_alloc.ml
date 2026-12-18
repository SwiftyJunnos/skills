(* expect-reject: attributes
*)
(* lhl-extended
*)
let[@zero_alloc custom] f (x : int) : int = x
