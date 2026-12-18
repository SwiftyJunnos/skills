(* expect-reject: primitive %obj_magic
*)
(* lhl-extended
*)
external magic : int -> int = "%obj_magic"
let f (x : int) : int = magic x
