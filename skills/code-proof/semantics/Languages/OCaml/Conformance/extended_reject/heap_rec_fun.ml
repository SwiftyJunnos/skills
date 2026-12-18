(* expect-reject: local let rec
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (x : int) : int = let rec l = x :: l in List.hd l
