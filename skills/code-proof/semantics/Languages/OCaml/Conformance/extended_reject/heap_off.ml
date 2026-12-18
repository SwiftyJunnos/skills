(* expect-reject: type outside slice
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
let f (x : int) : int = let r = ref x in r := 1; !r
