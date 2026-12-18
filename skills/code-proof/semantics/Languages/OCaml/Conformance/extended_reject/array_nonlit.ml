(* expect-reject: array conversion of a non-literal
*)
(* lhl-extended
*)
external freeze : int array -> int array = "%identity"
let f (a : int array) : int array = freeze a
