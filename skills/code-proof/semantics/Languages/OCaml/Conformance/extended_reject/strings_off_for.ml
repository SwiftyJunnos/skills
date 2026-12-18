(* expect-reject: Texp_for
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (n : int) : int = let r = ref 0 in for i = 1 to n do r := !r + i done; !r
