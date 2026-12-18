exception User of int
exception Pair of int * int
exception Chunk of int list
exception Empty
let user (n : int) : int = raise (User n)
let pair (n : int) : int = raise (Pair (n,n+1))
let chunk (xs : int list) : int = raise (Chunk xs)
let empty () : int = raise Empty
let catch (n : int) : int = try user n with User x when x > 3 -> x + 1 | User _ -> 0
let rethrow (n : int) : int = try user n with Not_found -> 0
let failed () : int = failwith "specific message"
let invalid () : int = invalid_arg "index out of bounds"
let builtin (n : int) : int = try List.nth [] n with Invalid_argument _ -> 1 | Failure _ -> 2
let constant () : int = try raise Not_found with Not_found -> 9
(* lhl-case: user [3]
*)
(* lhl-case: user [4]
*)
(* lhl-case: pair [3]
*)
(* lhl-case: chunk [[1,2]]
*)
(* lhl-case: empty [{"unit":true}]
*)
(* lhl-case: catch [3]
*)
(* lhl-case: catch [4]
*)
(* lhl-case: rethrow [3]
*)
(* lhl-case: failed [{"unit":true}]
*)
(* lhl-case: invalid [{"unit":true}]
*)
(* lhl-case: builtin [-1]
*)
(* lhl-case: builtin [0]
*)
(* lhl-case: constant [{"unit":true}]
*)
