(* expect-reject: array literal outside an %identity conversion of a top-level table
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (x : int) : int = let a = [| x; x |] in a.(0) <- 1; a.(1)
