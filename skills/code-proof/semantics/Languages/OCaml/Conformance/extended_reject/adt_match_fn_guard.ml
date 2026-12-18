(* expect-reject: function value
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
let apply ~f (x : int) : int = f x
let f (d : int) (x : int) : int = apply ~f:(match d with 0 when x > 0 -> (fun y -> y) | _ -> (fun y -> y + 1)) x
