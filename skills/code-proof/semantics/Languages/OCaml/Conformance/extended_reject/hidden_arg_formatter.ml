(* expect-reject: hidden argument formatter
*)
(* lhl-extended
*)
(* lhl-hidden-arg: raise_s:message
*)
(* lhl-slice: f
*)
type sexp = int
exception Raise_s
let message (s : string) (_ : (string * sexp) list) : sexp = String.length s
let risky (i : int) : sexp = 10 / i
let raise_s _ = raise Raise_s
let f (i : int) : int = if i <= 1 then raise_s (message "m" [ "", risky i ]) else i
