(* expect-reject: local open form
*)
(* lhl-extended
*)
module M = struct let g (x : int) : int = x end
let f (x : int) : int = let open! M in g x
