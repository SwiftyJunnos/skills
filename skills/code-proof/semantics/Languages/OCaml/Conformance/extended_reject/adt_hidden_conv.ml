(* expect-reject: hidden argument formatter
*)
(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-hidden-arg: Error.raise_s:Sexp.message:conv
*)
exception Raise_s
module Sexp = struct
  type t = Atom of string | List of t list
  let message (_ : string) (_ : (string * t) list) : t = List []
end
module Error = struct
  let raise_s (_ : Sexp.t) = raise Raise_s
end
let fail ~key ~other = Error.raise_s (Sexp.message "failed" [ "key", key |> other ])
let c (x : int) = Sexp.Atom (if x = 0 then "a" else "b")
let f (x : int) : int = if x > 0 then fail ~key:x ~other:c else x
