(* expect-reject: exception message characters
*)
let f () : int = invalid_arg "line\n"
