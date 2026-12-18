(* expect-reject: Omitted
*)
(* lhl-extended
*)
let two (a : int) ~(b : int) : bool = a = b
let use ~(g : int -> bool) : bool = g 1
let h (x : int) : bool = use ~g:(two ~b:x)
