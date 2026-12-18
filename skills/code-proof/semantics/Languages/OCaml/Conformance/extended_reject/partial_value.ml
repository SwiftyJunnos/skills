(* expect-reject: type outside slice
*)
(* lhl-extended
*)
(* lhl-closures
*)
let two ~(a : int) (b : int) : bool = a = b
let h (x : int) : bool = let g = two ~a:x in g 3
