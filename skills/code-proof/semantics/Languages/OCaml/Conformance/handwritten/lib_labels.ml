(* lhl-slice: use_labels,use_order,nested,round,prim_alias,consts,lazy_ops
*)
(* lhl-lib:fail_named
*)
external ( +! ) : int -> int -> int = "%addint"
external ( <! ) : int -> int -> bool = "%lessthan"
let zero = 0
let one = 1
let z = zero
let add = ( + )
let sub3 ~a ~b ~c = a - b - c
let use_labels (x : int) (y : int) : int = sub3 ~a:x ~b:y ~c:7
let use_order (x : int) (y : int) : int = sub3 ~c:x ~a:y ~b:3
let pick ~(flag : bool) ~(lo : int) ~(hi : int) : int = if flag then lo else hi
let nested (f : bool) (x : int) : int = pick ~flag:(not f) ~lo:(sub3 ~a:x ~b:1 ~c:2) ~hi:x
let[@inline never] fail_named ~(name : string) (m : int) : unit = invalid_arg (name ^ string_of_int m)
let round ~(name : string) ~(x : int) ~(m : int) : int = if m <= 0 then fail_named ~name m; if x < 0 then ((x + one) / m) - one else if x < 0 then ((x + one) / m) - one else x / m
let prim_alias (a : int) (b : int) : int * bool = (add a b +! z, a <! b)
let consts (x : int) : int = x * one + zero
let lazy_ops (a : bool) (b : bool) : bool = (a && not b) || (b && a)
(* lhl-case: use_labels [10,3]
*)
(* lhl-case: use_labels [-4611686018427387904,1]
*)
(* lhl-case: use_order [10,3]
*)
(* lhl-case: use_order [4611686018427387903,-1]
*)
(* lhl-case: nested [true,5]
*)
(* lhl-case: nested [false,5]
*)
(* lhl-case: round [{"string":"rd"},-7,2]
*)
(* lhl-case: round [{"string":"rd"},7,2]
*)
(* lhl-case: round [{"string":"rd"},-4611686018427387904,3]
*)
(* lhl-case: round [{"string":"rd"},5,0]
*)
(* lhl-case: prim_alias [4611686018427387903,1]
*)
(* lhl-case: prim_alias [-3,9]
*)
(* lhl-case: prim_alias [5,5]
*)
(* lhl-case: consts [42]
*)
(* lhl-case: lazy_ops [true,false]
*)
(* lhl-case: lazy_ops [true,true]
*)
(* lhl-case: lazy_ops [false,true]
*)
