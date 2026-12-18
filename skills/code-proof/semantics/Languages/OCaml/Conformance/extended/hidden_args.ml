(* lhl-extended
*)
(* lhl-hidden-arg: raise_s:message:sexp_of_int
*)
(* lhl-slice: log2ish,two,order
*)
type sexp = int
exception Raise_s
let message (s : string) (fs : (string * sexp) list) : sexp =
  String.length s + List.fold_left (fun a (k, v) -> a + String.length k + v) 0 fs
let sexp_of_int (i : int) : sexp = String.length (string_of_int i)
let raise_s _ = raise Raise_s
let log2ish (i : int) : int =
  if i <= 0 then raise_s (message "[log2ish] got invalid input" [ "", sexp_of_int i ]);
  i + 1
let two (i : int) (j : int) : int =
  if i = j then raise_s (message "equal" [ "i", sexp_of_int i; "j", sexp_of_int j ]) else i - j
let order (i : int) : int =
  (if i = 0 then raise_s (message "zero" []) else i) + (if i < 0 then invalid_arg "neg" else 1)
(* lhl-case: log2ish [0]
*)
(* lhl-case: log2ish [-5]
*)
(* lhl-case: log2ish [4611686018427387903]
*)
(* lhl-case: two [3, 3]
*)
(* lhl-case: two [3, 4]
*)
(* lhl-case: order [0]
*)
(* lhl-case: order [-1]
*)
(* lhl-case: order [5]
*)
