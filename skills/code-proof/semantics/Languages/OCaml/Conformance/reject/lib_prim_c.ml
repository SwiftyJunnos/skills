(* expect-reject: primitive caml_int_compare
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
external cmp : int -> int -> int = "caml_int_compare"
let f (x : int) : int = cmp x 2
