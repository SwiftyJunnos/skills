(* expect-reject: integer format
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
(* lhl-sort
*)
(* lhl-intconv
*)
external format_int : string -> int -> string = "caml_format_int"
let g (f : string) (a : int) : string = format_int f a
