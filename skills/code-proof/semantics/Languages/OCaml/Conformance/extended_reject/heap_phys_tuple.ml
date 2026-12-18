(* expect-reject: physical equality type
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (x : int) : bool = let p = (x, x) in p == p
