(* lhl-extended
*)
type s = Neg | Zero | Pos
type r = { sign : s; hr : int; min : int; sec : int }
let make (t : int) : r =
  { sign = (if t < 0 then Neg else if t > 0 then Pos else Zero); hr = abs t / 3600; min = abs t mod 3600 / 60; sec = abs t mod 60 }
let sum { sign; hr; min; sec } : int =
  let x = hr * 3600 + min * 60 + sec in match sign with Neg -> - x | _ -> x
let round (t : int) : int = sum (make t)
let hr_of (t : int) : int = let { hr; _ } = make t in hr
let order (x : int) : r = { min = (if x = 0 then invalid_arg "min" else 1); sign = Pos; sec = (if x = 0 then failwith "sec" else 2); hr = 3 }
let sign_of (t : int) : s = let { sign; hr = _; min = _; sec = _ } = make t in sign
(* lhl-case: round [3725]
*)
(* lhl-case: round [-3725]
*)
(* lhl-case: round [0]
*)
(* lhl-case: round [-4611686018427387904]
*)
(* lhl-case: hr_of [7300]
*)
(* lhl-case: order [0]
*)
(* lhl-case: order [1]
*)
(* lhl-case: make [-7322]
*)
(* lhl-case: sign_of [5]
*)
