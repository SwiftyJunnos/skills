(* lhl-extended
*)
let mk ~y ~m ~d : int = y * 10000 + m * 100 + d
let f1 (a : int) : int = mk ~y:a ~m:2 ~d:3
let f2 (a : int) : int = mk ~d:a ~y:1 ~m:2
let pass0 ~year ~month : int = mk ~y:year ~m:month ~d:0
let pass () : int = pass0 ~month:7 ~year:3
let sub ~(a : int) (b : int) : int = a - b
let f3 (x : int) : int = sub 1 ~a:x
let apply (t : int) ~(f : week:int -> year:int -> int * int) : int * int = f ~week:t ~year:(t + 1)
let pair (t : int) : int * int = apply t ~f:(fun ~week ~year -> (week, year))
let fst_ (t : int) : int = fst (apply t ~f:(fun ~week ~year:_ -> (week, 0)))
let order (a : int) : int = mk ~d:(if a = 0 then invalid_arg "d" else 1) ~y:(if a = 0 then failwith "y" else 2) ~m:3
(* lhl-case: f1 [2024]
*)
(* lhl-case: f2 [9]
*)
(* lhl-case: pass [{"unit":true}]
*)
(* lhl-case: f3 [10]
*)
(* lhl-case: pair [5]
*)
(* lhl-case: fst_ [-4]
*)
(* lhl-case: order [0]
*)
(* lhl-case: order [1]
*)
