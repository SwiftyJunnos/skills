(* expect-reject: Ptyp_variant
*)
(* lhl-extended
*)
let f (dir : [ `Up | `Down ]) (x : int) : int = match dir with `Up -> x | `Down -> x - 1
let g (x : int) : int = f `Up x
