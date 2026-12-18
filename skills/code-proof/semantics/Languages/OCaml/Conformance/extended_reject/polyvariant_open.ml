(* expect-reject: type outside slice
*)
(* lhl-extended
*)
let f (d : int) : int =
  let c = if d = 0 then `Up else `Down in
  match c with `Up -> 1 | `Down -> 2
