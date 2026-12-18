let f (a : int) (b : int) : int * int * int * int * int = (a + b, a - b, a * b, -a, abs a)
let quot (a : int) (b : int) : int * int = (let q = a / b in let r = a mod b in (q,r))
let order (a : int) (b : int) : bool * bool * bool * bool * bool * bool * int * int = (a = b, a <> b, a < b, a <= b, a > b, a >= b, min a b, max a b)
(* lhl-case: f [4611686018427387903,1]
*)
(* lhl-case: f [-4611686018427387904,-1]
*)
(* lhl-case: f [4611686018427387903,2]
*)
(* lhl-case: quot [-7,2]
*)
(* lhl-case: quot [7,-2]
*)
(* lhl-case: quot [-4611686018427387904,-1]
*)
(* lhl-case: quot [5,0]
*)
(* lhl-case: order [1,2]
*)
(* lhl-case: order [2,2]
*)
