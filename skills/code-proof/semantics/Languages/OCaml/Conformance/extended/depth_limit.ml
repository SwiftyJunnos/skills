(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-depth: 3000
*)
(* A program's own call-depth bound (Program.depthLimit, --depth-limit; the oracle's
   counter runs at the same bound): a walk 3000 calls deep is RESOURCE on both sides,
   2998 is not; the lambda frames count on both sides. *)
let rec walk (t : int) ~(skip : int -> bool) (k : int) : int =
  if skip t then walk (t + 1) ~skip k else if k = 0 then t else walk (t + 1) ~skip (k - 1)
let w (k : int) : int = walk 0 ~skip:(fun d -> d < 0) k
let w2 (k : int) (lo : int) : int = walk 0 ~skip:(fun d -> d < lo) k
(* lhl-case: w [2997]
*)
(* lhl-case: w [2998]
*)
(* lhl-case: w [2999]
*)
(* lhl-case: w [3000]
*)
(* lhl-case: w2 [1000,1997]
*)
(* lhl-case: w2 [1000,1998]
*)
(* lhl-case: w2 [1000,1999]
*)
