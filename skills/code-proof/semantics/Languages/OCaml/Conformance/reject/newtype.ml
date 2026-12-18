(* expect-reject: Texp_newtype
*)
let f (type a) (x : int) : int = let (_ : a list) = [] in x
