(* expect-reject: optional parameter default
*)
(* lhl-extended
*)
let f ?(dir = `Up) (x : int) : int = match dir with `Up -> x | _ -> x - 1
let g (x : int) : int = f x
