(* expect-reject: attributes
*)
let f (x : int) : int = x [@@warning "-8"]
