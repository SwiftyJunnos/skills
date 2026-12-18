(* expect-reject: Immediate64 rule
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
module type S = sig val g : int -> int end
module A = struct let g (x : int) : int = x + 1 end
let impl : (module S) = (module A : S)
include (val impl : S)
let f (x : int) : int = g x
