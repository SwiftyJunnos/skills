(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-hidden-arg: Error.raise_s:Sexp.message:conv
*)
(* --adt companions (Base's map.ml): %raise_notrace externals, lists of non-int elements
   (`.any`), record field access, a function-valued argument chosen by a match of lambdas,
   hidden arguments built by a function-valued variable named as a formatter (`x |> conv`),
   primed top-level names, simultaneous let. *)
type ('k, 'v) t = Empty | Leaf of { key : 'k; data : 'v } | Two of ('k, 'v) t * ('k, 'v) t
type 'a wl = { tree : 'a; length : int }
exception B of int
exception Raise_s
module Sexp = struct
  type t = Atom of string | List of t list
  let message (_ : string) (_ : (string * t) list) : t = List []
end
module Error = struct
  let raise_s (_ : Sexp.t) = raise Raise_s
end
external raise_notrace : exn -> 'a = "%raise_notrace"
let notrace (x : int) : int = try (if x > 0 then raise_notrace (B x) else 0) with B n -> n + 1
let notrace_escapes (x : int) : int = if x > 0 then raise_notrace (B x) else x
let rec pairs t acc = match t with
  | Empty -> acc
  | Leaf { key; data } -> (key, data) :: acc
  | Two (a, b) -> pairs a (pairs b acc)
let rec sum_pairs l = match l with [] -> 0 | (k, d) :: r -> k * 10 + d + 3 * sum_pairs r
let tree_of (x : int) = Two (Leaf { key = x; data = 1 }, Two (Empty, Leaf { key = x + 1; data = 2 }))
let list_sum (x : int) : int = sum_pairs (pairs (tree_of x) [])
let list_len (x : int) : int = List.length (pairs (tree_of x) [ (0, 0) ])
let wl_of x = { tree = tree_of x; length = x * 2 }
let field (x : int) : int = (wl_of x).length + List.length (pairs (wl_of x).tree [])
let field_raise (x : int) : int = (if x = 0 then raise (B 7) else wl_of x).length
let apply ~f (x : int) : int = f x + f 1
let choose (d : int) (k : int) (x : int) : int =
  apply ~f:(match d with 0 -> (fun y -> y + k) | 1 -> (fun y -> y * k) | _ -> (fun y -> y - k)) x
let fail ~key ~conv = Error.raise_s (Sexp.message "failed" [ "key", key |> conv ])
let fail2 ~key ~conv = Error.raise_s (Sexp.message "failed" [ "key", conv key; "x", Sexp.Atom "y" ])
let conv_int (x : int) = Sexp.Atom (if x = 0 then "zero" else "nonzero")
let hidden (x : int) : int = if x > 5 then fail ~key:x ~conv:conv_int else if x > 2 then fail2 ~key:x ~conv:conv_int else x
let f' (x : int) = x + 1
let g'' (x : int) : int = f' (f' x)
let primed (x : int) : int = g'' x
let let_and (x : int) : int = let a = f' x and b = (if x = 3 then raise (B x) else x * 2) in a - b
(* lhl-case: notrace [0]
*)
(* lhl-case: notrace [4]
*)
(* lhl-case: notrace_escapes [4]
*)
(* lhl-case: notrace_escapes [-4]
*)
(* lhl-case: list_sum [5]
*)
(* lhl-case: list_sum [4611686018427387903]
*)
(* lhl-case: list_len [1]
*)
(* lhl-case: field [3]
*)
(* lhl-case: field_raise [0]
*)
(* lhl-case: field_raise [2]
*)
(* lhl-case: choose [0,10,5]
*)
(* lhl-case: choose [1,10,5]
*)
(* lhl-case: choose [2,10,5]
*)
(* lhl-case: hidden [1]
*)
(* lhl-case: hidden [3]
*)
(* lhl-case: hidden [9]
*)
(* lhl-case: primed [9]
*)
(* lhl-case: let_and [3]
*)
(* lhl-case: let_and [4]
*)
