(* expect-reject: captured function value
*)
(* lhl-extended
*)
let g (h : int -> int) (y : int) : int = let k z = h z + y in k 1
