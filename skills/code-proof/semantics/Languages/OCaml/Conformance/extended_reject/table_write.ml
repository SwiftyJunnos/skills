(* expect-reject: mutable table used other than by a bounds-checked read
*)
(* lhl-extended
*)
let f =
  let t = [| 1; 2 |] in
  fun (i : int) -> Array.set t 0 i; t.(0)
