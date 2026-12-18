(* expect-reject: sprintf format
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
let g (a : int) : string = Stdlib.Printf.sprintf "%08x" a
