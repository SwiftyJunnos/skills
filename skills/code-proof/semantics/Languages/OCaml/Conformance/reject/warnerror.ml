(* expect-reject: attributes
*)
let f (x : int) : int = match x with 0 -> 1 [@@warnerror "-8"]
