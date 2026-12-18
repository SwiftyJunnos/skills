(* expect-reject: compiler check
*)
let f (xs : int list) : int = let x :: _ = xs in x
