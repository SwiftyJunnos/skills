(* expect-reject: type outside slice
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let f (x : int) : int = let s = "a" in ignore s; x
