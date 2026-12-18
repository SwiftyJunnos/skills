(* lhl-extended
*)
external ( .:() ) : int array -> int -> int = "%array_safe_get"
external freeze : int array -> int array = "%identity"
let tbl = freeze [| 0; 3; 2; 5; 0; 3; 5; 1; 4; 6; 2; 4 |]
let get (i : int) : int = tbl.:(i)
let neg = freeze [| -1; -4611686018427387904; 4611686018427387903 |]
let gn (i : int) : int = neg.:(i)
let pick (b : bool) (i : int) : int = let t = if b then tbl else neg in t.:(i)
let closed = let t = freeze [| 10; 20 |] in fun (i : int) -> t.:(i) + 1
let either (i : int) : int = try get i with _exn -> -7
(* lhl-case: get [0]
*)
(* lhl-case: get [11]
*)
(* lhl-case: get [12]
*)
(* lhl-case: get [-1]
*)
(* lhl-case: get [4611686018427387903]
*)
(* lhl-case: gn [1]
*)
(* lhl-case: gn [2]
*)
(* lhl-case: pick [true,3]
*)
(* lhl-case: pick [false,0]
*)
(* lhl-case: pick [false,5]
*)
(* lhl-case: closed [1]
*)
(* lhl-case: closed [2]
*)
(* lhl-case: either [12]
*)
(* lhl-case: either [2]
*)
