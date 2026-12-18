(* expect-reject: attributes
*)
let f (x : int) : int = x [@@ocaml.warning "-8"]
