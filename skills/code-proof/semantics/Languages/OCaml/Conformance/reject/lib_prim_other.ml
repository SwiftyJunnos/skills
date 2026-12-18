(* expect-reject: primitive %lslint
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
external ( <<< ) : int -> int -> int = "%lslint"
let f (x : int) : int = x <<< 2
