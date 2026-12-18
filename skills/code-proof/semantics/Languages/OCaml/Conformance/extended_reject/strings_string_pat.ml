(* expect-reject: Const_string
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
let f (s : string) : int = match s with "a" -> 1 | _ -> 0
