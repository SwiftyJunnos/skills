(* expect-reject: optional labelled parameter
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let f ?(x = 0) (y : int) : int = x + y
