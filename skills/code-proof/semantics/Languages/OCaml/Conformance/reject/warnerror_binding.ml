(* expect-reject: attributes
*)
let f (x : int) : int = x [@@ocaml.warnerror "-8"]
