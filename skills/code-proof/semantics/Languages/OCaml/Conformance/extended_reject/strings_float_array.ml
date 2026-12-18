(* expect-reject: type outside slice
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
(* lhl-strings
*)
external make_vect : int -> 'a -> 'a array = "caml_make_vect"
let f (n : int) : int = Array.length (make_vect n 1.5)
