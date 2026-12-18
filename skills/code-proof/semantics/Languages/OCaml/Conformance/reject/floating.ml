(* expect-reject: attributes
*)
[@@@ocaml.warnerror "-8"]
let f (x : int) : int = x
