(* expect-reject: type outside slice
*)
let f (x : int) : int = match (None : < > option) with None -> x | Some _ -> x
