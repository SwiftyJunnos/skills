(* expect-reject: type outside slice
*)
(* lhl-extended
*)
let f ?(x = 0) (y : int) : int = x + y
let h (y : int) : int = let k = f in k y
