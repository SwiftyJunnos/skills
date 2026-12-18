(* expect-reject: optional parameter default
*)
(* lhl-extended
*)
let g (x : int) : int = x + 1
let f ?(x = g 0) () : int = x
