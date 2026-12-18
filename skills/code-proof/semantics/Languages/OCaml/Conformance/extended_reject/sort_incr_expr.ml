(* expect-reject: incr/decr argument
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
(* lhl-strings
*)
(* lhl-sort
*)
external incr : int ref -> unit = "%incr"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
let pick (b : bool) (x : int ref) (y : int ref) : int ref = if b then x else y
let g (b : bool) : int = let x = ref 0 and y = ref 0 in incr (pick b x y); !x
