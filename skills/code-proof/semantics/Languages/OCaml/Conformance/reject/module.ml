(* expect-reject: Tstr_module
*)
module M = struct let x = 1 end
let f () : int = M.x
