(* expect-reject: bitwise type
*)
(* lhl-extended
*)
external ( land ) : bool -> bool -> bool = "%andint"
let f (a : bool) : bool = a land a
