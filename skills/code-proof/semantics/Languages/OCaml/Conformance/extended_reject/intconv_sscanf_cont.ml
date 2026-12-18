(* expect-reject: sscanf continuation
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
let g (s : string) : int = Stdlib.Scanf.sscanf s "%x" (fun x -> x)
