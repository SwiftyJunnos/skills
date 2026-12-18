(* expect-reject: exception name identity
*)
exception E
let f () : int = raise E
exception E
let g () : int = raise E
