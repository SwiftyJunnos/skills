(* lhl-extended
*)
let pack (y : int) (m : int) (d : int) : int = (y lsl 16) lor (m lsl 8) lor d
let year (t : int) : int = t lsr 16
let mon (t : int) : int = (t lsr 8) land 0xff
let day (t : int) : int = t land 0xff
let sh0 (x : int) : int = (x lsl 0) lor (x lsr 0)
let sh62 (x : int) : int * int = (x lsl 62, x lsr 62)
let bnd (a : int) (b : int) : int * int = (a land b, a lor b)
let big (x : int) : int = x lsl 1
let lit () : int = 1_000_000 + 0x7f + 0xFF_FF
(* lhl-case: pack [2024,2,29]
*)
(* lhl-case: pack [9999,12,31]
*)
(* lhl-case: pack [-1,0,0]
*)
(* lhl-case: year [655297567]
*)
(* lhl-case: year [-1]
*)
(* lhl-case: year [-4611686018427387904]
*)
(* lhl-case: mon [655297567]
*)
(* lhl-case: mon [-1]
*)
(* lhl-case: day [-256]
*)
(* lhl-case: sh0 [-5]
*)
(* lhl-case: sh62 [1]
*)
(* lhl-case: sh62 [-1]
*)
(* lhl-case: sh62 [3]
*)
(* lhl-case: bnd [-6,12]
*)
(* lhl-case: bnd [-4611686018427387904,4611686018427387903]
*)
(* lhl-case: bnd [-1,-1]
*)
(* lhl-case: big [4611686018427387903]
*)
(* lhl-case: big [-4611686018427387904]
*)
(* lhl-case: lit [{"unit":true}]
*)
external to_int : bool -> int = "%identity"
let off (x : int) : int = (x + to_int (x < 0)) / 4 - to_int (x < 0)
(* lhl-case: off [-5]
*)
(* lhl-case: off [7]
*)
