(* expect-reject: primitive %string_length
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let f (s : string) (x : int) : int = String.length s + x
