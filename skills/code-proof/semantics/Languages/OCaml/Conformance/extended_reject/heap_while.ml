(* expect-reject: Texp_while
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (x : int) : int = let r = ref x in while !r > 0 do r := !r - 1 done; !r
