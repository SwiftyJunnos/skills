let f (xs : int list) (n : int option) : int = match xs,n with
  | [], None -> 0
  | x :: _, Some y when x > y -> x
  | _, Some y -> y
  | x :: _, None -> x
let b (v : bool) : bool = match v with true -> false | false -> true
let u () : int = 7
let shadow (x : int) : int = let x = x + 1 in let x = x * 2 in x
(* lhl-case: f [[],null]
*)
(* lhl-case: f [[5],{"some":3}]
*)
(* lhl-case: f [[1],{"some":3}]
*)
(* lhl-case: f [[4],null]
*)
(* lhl-case: b [true]
*)
(* lhl-case: u [{"unit":true}]
*)
(* lhl-case: shadow [3]
*)
