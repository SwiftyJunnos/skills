(* expect-reject: Tpat_or
*)
let f (n : int) : int = match n with 0 | 1 -> 3 | _ -> 4
