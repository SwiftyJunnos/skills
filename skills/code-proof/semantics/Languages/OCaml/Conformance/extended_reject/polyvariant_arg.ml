(* expect-reject: optional parameter default
*)
(* lhl-extended
*)
let f ?(dir = `Up) (x : int) : int = match dir with `Up -> x | `By k -> x + k
let g (x : int) : int = f ~dir:(`By 2) x
