(* expect-reject: partial application omitting non-contiguous parameters
*)
(* lhl-extended
*)
(* lhl-closures
*)
let f3 ~(a : int) (b : int) ~(c : int) (d : int) : bool = a + b + c = d
let use ~(g : int -> int -> bool) : bool = g 1 2
let h (x : int) : bool = use ~g:(f3 ~a:x ~c:x)
