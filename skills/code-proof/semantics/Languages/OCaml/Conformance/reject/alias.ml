(* expect-reject: Tpat_alias
*)
let f (xs : int list) : int list = match xs with [] -> [] | (_ :: _ as ys) -> ys
