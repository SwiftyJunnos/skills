(* expect-reject: primitive %string_safe_get
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
let f (s : string) : char = String.get s 0
