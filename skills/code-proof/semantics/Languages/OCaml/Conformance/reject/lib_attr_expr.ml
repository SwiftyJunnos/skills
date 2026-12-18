(* expect-reject: attributes
*)
(* lhl-slice: f
*)
(* lhl-lib:
*)
let f (x : int) : int = (x [@ocaml.warning "-8"]) + 1
