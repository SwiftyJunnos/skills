(* expect-reject: array literal element
*)
(* lhl-extended
*)
external freeze : int array -> int array = "%identity"
let t = freeze [| 1; 1 + 1 |]
let f (i : int) : int = Array.unsafe_get t i
