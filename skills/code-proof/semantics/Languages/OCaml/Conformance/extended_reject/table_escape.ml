(* expect-reject: mutable table used other than by a bounds-checked read
*)
(* lhl-extended
*)
let g (a : int array) : int = a.(0)
let f =
  let t = [| 1; 2 |] in
  fun (_ : int) -> g t
