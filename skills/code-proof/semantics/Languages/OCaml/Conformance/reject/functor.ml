(* expect-reject: Tmod_functor
*)
module F (X : sig val v : int end) = struct let f (x : int) : int = x + X.v end
let g (x : int) : int = x
