let f (xs : int list) (ys : int list) : int list * int * bool = (List.rev (xs @ ys), List.length xs, xs = ys)
let head (xs : int list) : int = List.hd xs
let tail (xs : int list) : int list = List.tl xs
let nth (xs : int list) (n : int) : int = List.nth xs n
let pair (p : int * int) : int * int = (snd p, fst p)
(* lhl-case: f [[1,2],[3]]
*)
(* lhl-case: f [[],[]]
*)
(* lhl-case: head [[]]
*)
(* lhl-case: head [[3,4]]
*)
(* lhl-case: tail [[]]
*)
(* lhl-case: tail [[3,4]]
*)
(* lhl-case: nth [[3,4],-1]
*)
(* lhl-case: nth [[3,4],2]
*)
(* lhl-case: nth [[3,4],1]
*)
(* lhl-case: pair [{"tuple":[3,4]}]
*)
