(* expect-reject: Tmod_constraint
*)
module M : sig val f : int -> int end = struct let f (x : int) : int = x end
let g (x : int) : int = M.f x
