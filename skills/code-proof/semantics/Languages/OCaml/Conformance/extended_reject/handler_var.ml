(* expect-reject: exception handler pattern
*)
(* lhl-extended
*)
let f () : int = try failwith "x" with e -> raise e
