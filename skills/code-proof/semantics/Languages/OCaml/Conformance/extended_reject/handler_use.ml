(* expect-reject: type outside slice
*)
(* lhl-extended
*)
let f () : int = try failwith "x" with _e -> (match _e with _ -> 1)
