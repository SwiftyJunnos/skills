(* expect-reject: type outside slice
*)
let f (x : int) : int = let (y : Option.(int t)) = Some x in match y with None -> 0 | Some z -> z
