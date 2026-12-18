(* expect-reject: type outside slice
*)
(* lhl-slice: f
*)
let f (x : int) : int = List.length (List.map (fun y -> y) [x])
