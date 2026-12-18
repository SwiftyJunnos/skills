(* expect-reject: array literal outside
*)
(* lhl-extended
*)
let t = [| 1 |]
let f () : int = Array.unsafe_get t 0
