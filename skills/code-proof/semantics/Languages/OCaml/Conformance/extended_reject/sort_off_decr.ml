(* expect-reject: primitive %decr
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

external decr : int ref -> unit = "%decr"
external ref : 'a -> 'a ref = "%makemutable"
external ( ! ) : 'a ref -> 'a = "%field0"
let g (n : int) : int = let r = ref n in decr r; !r
