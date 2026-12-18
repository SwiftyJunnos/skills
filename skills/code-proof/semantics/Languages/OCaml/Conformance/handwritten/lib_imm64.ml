(* lhl-slice: inc,cmp,bounds,divs
*)
(* lhl-lib:
*)
module Emul = struct
  type t = int64
  let ( + ) = Int64.add
  let ( < ) (a : t) (b : t) = Int64.compare a b < 0
  let ( / ) = Int64.div
end
module Imm = struct
  type t = int
  external ( + ) : int -> int -> int = "%addint"
  external ( < ) : int -> int -> bool = "%lessthan"
  external ( / ) : int -> int -> int = "%divint"
  let one = 1
end
module type S = sig
  type t
  val ( + ) : t -> t -> t
  val ( < ) : t -> t -> bool
  val ( / ) : t -> t -> t
end
include Sys.Immediate64.Make (Imm) (Emul)
module Backend = struct
  module type S = S with type t := t
  module Native = struct
    include Imm
  end
  let impl : (module S) =
    match repr with
    | Immediate -> (module Native : S)
    | Non_immediate -> (module Emul : S)
end
include (val Backend.impl : Backend.S)
let[@inline] [@zero_alloc] inc (x : t) (y : t) : t = x + y
let cmp (a : t) (b : t) : bool = a < b
let bounds (x : t) (m : t) : t * bool = (x + m, x < m)
let[@inline never] divs (a : t) (b : t) : t = a / b
(* lhl-case: inc [4611686018427387903,1]
*)
(* lhl-case: inc [-5,3]
*)
(* lhl-case: cmp [1,2]
*)
(* lhl-case: cmp [2,1]
*)
(* lhl-case: cmp [7,7]
*)
(* lhl-case: bounds [1,4611686018427387903]
*)
(* lhl-case: bounds [-4611686018427387904,-1]
*)
(* lhl-case: divs [-7,2]
*)
(* lhl-case: divs [7,0]
*)
(* lhl-case: divs [-4611686018427387904,-1]
*)
