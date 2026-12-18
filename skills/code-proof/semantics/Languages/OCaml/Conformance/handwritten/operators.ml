(* lhl-slice: shadow,order_ops,lit_div,fnargs
*)
exception Boom of int
let ( + ) (a : int) (b : int) : int = a - b
let ( *! ) (a : int) (b : int) : int = a * b * 2
let pred (x : int) : int = x * 10
let boom (x : int) : int = raise (Boom x)
let shadow (x : int) : int * int * int = let a = x + 1 in let b = x *! 3 in (a, b, pred x)
let order_ops (a : int) (b : int) : int * int = (compare a b, compare b a)
let lit_div (x : int) : int = x / 7 - boom (x mod 3)
let pick (f : int -> int -> int) (g : int -> int -> int) (a : int) (b : int) : int = let x = f a b in x * 3 - g b a
let fnargs (a : int) (b : int) : int = pick ( *! ) ( + ) a b
let not_translated = ref 0
(* lhl-case: shadow [5]
*)
(* lhl-case: shadow [-4611686018427387904]
*)
(* lhl-case: order_ops [3,4]
*)
(* lhl-case: order_ops [4,4]
*)
(* lhl-case: lit_div [-15]
*)
(* lhl-case: fnargs [2,9]
*)
(* lhl-case: fnargs [4611686018427387903,2]
*)
