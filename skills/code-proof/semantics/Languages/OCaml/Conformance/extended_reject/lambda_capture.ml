(* expect-reject: lambda capturing variables
*)
(* lhl-extended
*)
let ap ~(f : int -> int) : int = f 1
let g (y : int) : int = ap ~f:(fun x -> x + y)
