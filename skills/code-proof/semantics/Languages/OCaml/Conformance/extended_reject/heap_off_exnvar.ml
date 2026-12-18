(* expect-reject: exception handler pattern
*)
(* lhl-extended
*)
exception E of int
let f (x : int) : int = try (if x > 0 then raise (E x) else x) with e -> raise e
