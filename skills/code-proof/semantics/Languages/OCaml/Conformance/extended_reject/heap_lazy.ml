(* expect-reject: Texp_lazy
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (x : int) : int = Lazy.force (lazy (x + 1))
