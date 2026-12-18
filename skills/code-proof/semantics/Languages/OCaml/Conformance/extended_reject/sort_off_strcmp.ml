(* expect-reject: primitive caml_string_compare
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

external string_compare : string -> string -> int = "caml_string_compare"
let g (a : string) (b : string) : int = string_compare a b
