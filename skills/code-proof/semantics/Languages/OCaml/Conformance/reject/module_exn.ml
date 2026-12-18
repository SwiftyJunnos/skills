(* expect-reject: exception outside the main unit
*)
module M = struct exception E let f (x : int) : int = if x > 0 then raise E else x end
let g (x : int) : int = M.f x
