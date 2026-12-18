(* lhl-extended
*)
module I = struct
  external ( + ) : int -> int -> int = "%addint"
  let twice (x : int) : int = x + x
end
module P = I
let opened (x : int) : int = let open I in twice x + 1
let aliased (x : int) : int = P.twice x
let lifted (y : int) (m : int) (d0 : int) : int =
  let rec try_ d = if d > y + m then try_ (d - 1) else d * 10 + m in
  try_ d0
let helper (a : int) : int =
  let bad ~year msg = ignore msg; invalid_arg "never shown" + year in
  if a < 0 then bad ~year:a "neg" else a
(* lhl-case: opened [20]
*)
(* lhl-case: aliased [21]
*)
(* lhl-case: lifted [5,3,20]
*)
(* lhl-case: lifted [5,3,2]
*)
(* lhl-case: helper [-3]
*)
(* lhl-case: helper [3]
*)
