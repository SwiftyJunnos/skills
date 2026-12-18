(* expect-reject: partial application argument
*)
(* lhl-extended
*)
(* lhl-closures
*)
let two ~(a : int) (b : int) : bool = a = b
let use ~(g : int -> bool) : bool = g 1
let h (x : int) : bool = use ~g:(two ~a:(x + 1))
