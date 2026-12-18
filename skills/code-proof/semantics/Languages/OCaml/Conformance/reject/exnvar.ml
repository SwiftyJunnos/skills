(* expect-reject: exception handler pattern
*)
let f () : int = try failwith "x" with e -> raise e
