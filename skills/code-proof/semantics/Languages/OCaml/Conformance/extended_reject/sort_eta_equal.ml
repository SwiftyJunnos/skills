(* expect-reject: primitive as a function value: %equal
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
external ( = ) : 'a -> 'a -> bool = "%equal"
let app (f : string -> string -> bool) (a : string) (b : string) : bool = f a b
let g (a : string) (b : string) : bool = app ( = ) a b
