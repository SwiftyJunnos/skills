(* lhl-extended
*)
let pick ?(dir = `Nearest) (x : int) : int =
  match dir with
  | `Nearest -> x
  | `Down -> x - 1
  | `Up -> x + 1
  | `Zero -> 0
let[@inline always] pick_inl ?(dir = `Up) (x : int) = pick ~dir x
let dflt (x : int) : int = pick x
let down (x : int) : int = pick ~dir:`Down x
let up (x : int) : int = pick ~dir:`Up x
let zero (x : int) : int = pick ~dir:`Zero x
let near (x : int) : int = pick ~dir:`Nearest x
let inl (x : int) : int = pick_inl x + pick_inl ~dir:`Down x
let chosen (d : int) (x : int) : int =
  pick ~dir:(if d = 0 then `Up else if d = 1 then `Down else `Zero) x
let classify ?(c = `Zero) () : int = match c with `Up | `Down -> 1 | `Zero -> 2
let orpat (d : int) : int =
  if d = 0 then classify ~c:`Up () else if d = 1 then classify ~c:`Down () else classify ()
let eqd ?(a = `Up) ?(b = `Down) () : int =
  (match a with `Up | `Down -> ()); (match b with `Up | `Down -> ());
  if a = b then 1 else 0
let same (a : int) (b : int) : int =
  eqd ~a:(if a = 0 then `Up else `Down) ~b:(if b = 0 then `Up else `Down) ()
let order (x : int) : int = pick ~dir:(if x = 0 then failwith "d" else `Up) (if x = 0 then invalid_arg "x" else x)
(* lhl-case: dflt [5]
*)
(* lhl-case: down [5]
*)
(* lhl-case: up [4611686018427387903]
*)
(* lhl-case: zero [5]
*)
(* lhl-case: near [-7]
*)
(* lhl-case: inl [10]
*)
(* lhl-case: chosen [0, 10]
*)
(* lhl-case: chosen [1, 10]
*)
(* lhl-case: chosen [2, 10]
*)
(* lhl-case: orpat [0]
*)
(* lhl-case: orpat [1]
*)
(* lhl-case: orpat [7]
*)
(* lhl-case: same [0, 0]
*)
(* lhl-case: same [0, 1]
*)
(* lhl-case: same [2, 3]
*)
(* lhl-case: order [0]
*)
(* lhl-case: order [3]
*)
