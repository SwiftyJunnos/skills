(* expect-reject: labelled parameter
*)
let f ?(x = 0) () : int = x
