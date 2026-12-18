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
let f (x : int) : bool = let l = [x] in l == l
