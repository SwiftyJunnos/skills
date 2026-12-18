(* expect-reject: or-pattern alternative
*)
(* lhl-extended
*)
let f (x : int option) : int = match x with (Some _ | None) -> 1
