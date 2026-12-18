(* expect-reject: string literal characters
*)
(* lhl-extended
*)
let g (s : string) : int = ignore s; 1
let f () : int = g "a\tb"
