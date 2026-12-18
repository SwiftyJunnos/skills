(* expect-reject: labelled argument
*)
(* lhl-slice: g
*)
(* lhl-lib:
*)
let g (y : int) : int = ListLabels.fold_left ~f:(fun a b -> a + b) ~init:y [1]
