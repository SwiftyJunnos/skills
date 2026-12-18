(* expect-reject: Tmod_ident
*)
module M = struct let f (x : int) : int = x end
module N = M
let g (x : int) : int = N.f x
