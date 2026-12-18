(* expect-reject: sscanf format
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
external id : 'a -> 'a = "%identity"
let g (s : string) : int = Stdlib.Scanf.sscanf s "%d" id
