(* expect-reject: primitive caml_array_blit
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

external unsafe_blit : 'a array -> int -> 'a array -> int -> int -> unit = "caml_array_blit"
external make : int -> 'a -> 'a array = "caml_make_vect"
let g (n : int) : unit = let a = make 3 0 in unsafe_blit a 0 a 1 n
