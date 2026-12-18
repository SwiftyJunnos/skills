(* expect-reject: hidden argument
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
let raise_s _ = raise Raise_s
let f (i : int) : int = if i <= 1 then raise_s (if i = 0 then failwith "x" else message "m" []) else i
