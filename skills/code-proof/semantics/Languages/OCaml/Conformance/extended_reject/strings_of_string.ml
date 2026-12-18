(* expect-reject: primitive %bytes_of_string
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
external of_string : string -> bytes = "%bytes_of_string"
let f (s : string) : int = Bytes.length (of_string s)
