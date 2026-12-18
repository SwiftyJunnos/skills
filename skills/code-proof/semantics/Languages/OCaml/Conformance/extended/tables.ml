(* lhl-extended
*)
(* A top-level closure over a mutable literal table that only bounds-checked reads use
   (`let t = [| ... |] in fun ...`, `t.(i)` = Stdlib's %array_safe_get). *)
let dow =
  let table = [| 0; 3; 2; 5; 0; 3; 5; 1; 4; 6; 2; 4 |] in
  fun (m : int) (d : int) -> (table.(m - 1) + d) mod 7
let two =
  let t = [| 10; -20 |] in
  fun (i : int) -> t.(i) + t.(1 - i)
(* lhl-case: dow [1,1]
*)
(* lhl-case: dow [12,30]
*)
(* lhl-case: dow [13,0]
*)
(* lhl-case: dow [0,0]
*)
(* lhl-case: two [0]
*)
(* lhl-case: two [1]
*)
(* lhl-case: two [2]
*)
