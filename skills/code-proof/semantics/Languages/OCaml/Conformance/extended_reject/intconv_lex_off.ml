(* expect-reject: primitive caml_lex_engine
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
(* lhl-strings
*)
(* lhl-sort
*)
external c_engine : Lexing.lex_tables -> int -> Lexing.lexbuf -> int = "caml_lex_engine"
let g (t : Lexing.lex_tables) (b : Lexing.lexbuf) : int = c_engine t 0 b
