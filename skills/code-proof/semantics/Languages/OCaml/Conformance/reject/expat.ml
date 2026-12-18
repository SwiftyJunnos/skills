(* expect-reject: Tpat_exception
*)
let f (xs : int list) : int = match List.hd xs with x -> x | exception Failure _ -> 0
