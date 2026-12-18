(* lhl-extended
*)
type m = A | B | C | D
type w = Sun | Mon | Tue
let of_int (i : int) : m = match i with 1 -> A | 2 -> B | 3 -> C | 4 -> D | _ -> invalid_arg "of_int"
let to_int (x : m) : int = match x with A -> 1 | B -> 2 | C -> 3 | D -> 4
let len (x : m) : int = match x with A | C -> 31 | B -> 28 | D -> 30
let small (i : int) : int = match i with 0 | 1 | 2 -> 0 | 3 -> 1 | _ -> 2
let eq (a : m) (b : m) : bool = a = b
let ne (a : w) (b : w) : bool = a <> b
let round (i : int) : int = to_int (of_int i)
let pick (b : bool) : w = if b then Mon else Tue
let next (x : w) : w = match x with Sun -> Mon | Mon -> Tue | Tue -> Sun
(* lhl-case: of_int [1]
*)
(* lhl-case: of_int [4]
*)
(* lhl-case: of_int [0]
*)
(* lhl-case: to_int [{"ctor":"C"}]
*)
(* lhl-case: len [{"ctor":"A"}]
*)
(* lhl-case: len [{"ctor":"B"}]
*)
(* lhl-case: len [{"ctor":"C"}]
*)
(* lhl-case: len [{"ctor":"D"}]
*)
(* lhl-case: small [2]
*)
(* lhl-case: small [3]
*)
(* lhl-case: small [-4611686018427387904]
*)
(* lhl-case: eq [{"ctor":"A"},{"ctor":"A"}]
*)
(* lhl-case: eq [{"ctor":"A"},{"ctor":"D"}]
*)
(* lhl-case: ne [{"ctor":"Sun"},{"ctor":"Tue"}]
*)
(* lhl-case: ne [{"ctor":"Mon"},{"ctor":"Mon"}]
*)
(* lhl-case: round [3]
*)
(* lhl-case: round [5]
*)
(* lhl-case: pick [true]
*)
(* lhl-case: next [{"ctor":"Tue"}]
*)
