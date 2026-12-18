(* lhl-extended
*)
(* lhl-closures
*)
(* Closures (--closures): capturing lambdas, local recursive functions capturing a
   function-valued parameter, labelled partial applications, closures passed on and
   called through several frames, a closure raising, and capture evaluation order. *)
exception Hit of int
let is_bd (t : int) ~(is_holiday : int -> bool) : bool = t mod 7 <> 0 && not (is_holiday t)
let rec first (t : int) ~(step : int) ~(condition : int -> bool) : int =
  if condition t then t else first (t + step) ~step ~condition
let round_fwd (t : int) ~(is_holiday : int -> bool) : int =
  first t ~step:1 ~condition:(is_bd ~is_holiday)
let skipping (t : int) ~(skip : int -> bool) (n : int) : int =
  let step = if n >= 0 then 1 else -1 in
  let rec loop t k =
    let t_next = t + step in
    if skip t then loop t_next k else if k = 0 then t else loop t_next (k - 1)
  in
  loop t (abs n)
let hol3 (d : int) : bool = d mod 3 = 0
let no_hol (_ : int) : bool = false
let r1 (t : int) : int = round_fwd t ~is_holiday:hol3
let r2 (t : int) : int = round_fwd t ~is_holiday:no_hol
let add_bd (t : int) ~(is_holiday : int -> bool) (n : int) : int =
  skipping t n ~skip:(fun d -> d mod 7 = 0 || is_holiday d)
let add_bd2 (t : int) ~(is_holiday : int -> bool) (n : int) : int =
  skipping (round_fwd ~is_holiday t) n ~skip:(fun d -> not (is_bd ~is_holiday d))
let b1 (t : int) (n : int) : int = add_bd t ~is_holiday:hol3 n
let b2 (t : int) (n : int) : int = add_bd2 t ~is_holiday:hol3 n
let b3 (t : int) (n : int) : int = add_bd2 t ~is_holiday:no_hol n
(* A capturing lambda over two variables, one of them an int. *)
let thresh (lo : int) (hi : int) (t : int) : int = first t ~step:1 ~condition:(fun d -> d >= lo && d mod hi = 0)
(* A closure that raises when called. *)
let raiser (k : int) (d : int) : bool = if d = k then raise (Hit d) else false
let raising (t : int) (k : int) : int = try first t ~step:1 ~condition:(raiser k) with Hit d -> 1000 + d
(* Partial application omitting the last labelled block, and one with arguments after. *)
let three ~(a : int) ~(b : int) (c : int) : bool = a + b = c
let p1 (x : int) : int = first 0 ~step:1 ~condition:(three ~a:x ~b:2)
let mid (a : int) ~(f : int -> int -> int) (b : int) : int = f a b
let sub3 (a : int) (b : int) (c : int) : int = a - 10 * b + 100 * c
let p2 (x : int) : int = mid 1 ~f:(fun u v -> sub3 x u v) 2
(* Labelled partial application keeping a later positional argument. *)
let lab ~(k : int) (t : int) ~(m : int) : bool = (t + k) mod m = 0
let p3 (k : int) : int = first 1 ~step:1 ~condition:(lab ~k ~m:5)
(* Capture through two levels: a local function capturing a closure parameter. *)
let twice (t : int) ~(skip : int -> bool) : int =
  let rec go t n = if n = 0 then t else if skip t then go (t + 1) n else go (t + 1) (n - 1) in
  go t 2
let tw (t : int) (lo : int) : int = twice t ~skip:(fun d -> d < lo)
(* Deep walk: skipping recurses once per step (depth = steps). *)
let deep (n : int) : int = skipping 0 ~skip:no_hol n
(* lhl-case: r1 [0]
*)
(* lhl-case: r1 [3]
*)
(* lhl-case: r1 [5]
*)
(* lhl-case: r2 [7]
*)
(* lhl-case: r2 [-7]
*)
(* lhl-case: b1 [1,0]
*)
(* lhl-case: b1 [6,0]
*)
(* lhl-case: b1 [1,10]
*)
(* lhl-case: b1 [20,-10]
*)
(* lhl-case: b2 [0,0]
*)
(* lhl-case: b2 [6,1]
*)
(* lhl-case: b2 [6,-1]
*)
(* lhl-case: b3 [14,3]
*)
(* lhl-case: b3 [14,-3]
*)
(* lhl-case: thresh [10,4,0]
*)
(* lhl-case: thresh [10,4,13]
*)
(* lhl-case: raising [0,5]
*)
(* lhl-case: raising [6,5]
*)
(* lhl-case: p1 [3]
*)
(* lhl-case: p1 [-9]
*)
(* lhl-case: p2 [7]
*)
(* lhl-case: p3 [2]
*)
(* lhl-case: p3 [5]
*)
(* lhl-case: tw [0,0]
*)
(* lhl-case: tw [0,5]
*)
(* lhl-case: deep [250]
*)
(* lhl-case: deep [254]
*)
(* lhl-case: deep [255]
*)
(* lhl-case: deep [-300]
*)
