(* expect-reject: identifier length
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

external length : 'a array -> int = "%array_length"
external make : int -> 'a -> 'a array = "caml_make_vect"
let app (f : int array -> int) (a : int array) : int = f a
let g (n : int) : int = app length (make n 0)
