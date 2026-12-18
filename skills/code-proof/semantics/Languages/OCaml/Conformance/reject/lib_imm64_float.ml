(* expect-reject: type outside slice
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
module Emul = struct type t = int64 end
module Imm = struct type t = bool end
include Sys.Immediate64.Make (Imm) (Emul)
let f (x : t) : t = x
