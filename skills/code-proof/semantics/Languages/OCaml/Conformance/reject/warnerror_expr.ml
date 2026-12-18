(* expect-reject: attributes
*)
let f (x : int) : int = (x [@warnerror "-8"])
