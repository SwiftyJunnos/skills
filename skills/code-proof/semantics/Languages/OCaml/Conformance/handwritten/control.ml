let rec sum (xs : int list) : int = match xs with [] -> 0 | x :: rest -> x + sum rest
let rec even (n : int) : bool = if n = 0 then true else odd (n - 1)
and odd (n : int) : bool = if n = 0 then false else even (n - 1)
let choose (b : bool) (x : int) : int = if b then x else -x
let safe (b : bool) : bool = (b && (1 / 0 = 0)) || not b
let cases : int list -> int = function [] -> 0 | x :: _ -> x
(* lhl-case: sum [[1,2,3]]
*)
(* lhl-case: sum [[4611686018427387903,1]]
*)
(* lhl-case: even [12]
*)
(* lhl-case: odd [11]
*)
(* lhl-case: choose [false,3]
*)
(* lhl-case: safe [false]
*)
(* lhl-case: safe [true]
*)
(* lhl-case: cases [[4,5]]
*)
