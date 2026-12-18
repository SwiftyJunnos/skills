(* expect-reject: simultaneous let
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
external ( - ) : int -> int -> int = "%subint"
external ( = ) : int -> int -> bool = "%equal"
let g (n : int) : bool =
  let rec even m = if m = 0 then true else odd (m - 1)
  and odd m = if m = 0 then false else even (m - 1)
  and k = 3 in
  even (n - k)
