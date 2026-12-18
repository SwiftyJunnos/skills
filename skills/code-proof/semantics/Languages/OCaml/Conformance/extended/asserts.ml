(* lhl-extended
*)
let pos (d : int) : int = assert (d >= 1); d - 1
let rec down (d : int) : int = if d = 3 then 99 else (assert (d >= 1); down (d - 1))
let rec count (y : int) (d : int) : int =
  try (if d > y then invalid_arg "big" else d) with
  | _exn -> assert (d >= 1); count y (d - 1)
let both (a : int) : int * int = (pos a, pos (a + 1))
(* lhl-case: pos [1]
*)
(* lhl-case: pos [0]
*)
(* lhl-case: down [5]
*)
(* lhl-case: down [2]
*)
(* lhl-case: count [3,31]
*)
(* lhl-case: count [-5,31]
*)
(* lhl-case: both [0]
*)
(* lhl-case: both [-1]
*)
