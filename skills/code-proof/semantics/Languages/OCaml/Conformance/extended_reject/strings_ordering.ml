(* expect-reject: ordering type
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
external ( < ) : 'a -> 'a -> bool = "%lessthan"
let f (s : string) (t : string) : bool = s < t
