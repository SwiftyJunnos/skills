(* lhl-extended
*)
type s = Neg | Zero | Pos
let mk ?sign:(sg = Pos) ?(a = 0) ?(b = 7) ?c () : int =
  let x = a * 100 + b + (match c with Some v -> v * 10000 | None -> 0) in
  match sg with Neg -> - x | Pos | Zero -> x
let all (a : int) : int = mk ~sign:Neg ~a ~b:a ~c:a ()
let some (a : int) : int = mk ~b:a ()
let none (_ : int) : int = mk ()
let pass ?a ?c () : int = mk ?a ~b:1 ?c ()
let pass_some (x : int) : int = pass ~a:x ()
let pass_both (x : int) : int = pass ~c:x ~a:(x + 1) ()
let leap ?sec ?ms () : int =
  let ms = match sec with Some 60 -> Some 0 | _ -> ms in
  mk ?a:sec ?c:ms ()
let leap1 (s : int) (m : int) : int = leap ~sec:s ~ms:m ()
let leap2 (m : int) : int = leap ~ms:m ()
let order (x : int) : int = mk ~a:(if x = 0 then invalid_arg "a" else x) ~b:(if x = 0 then failwith "b" else x) ()
let ovf (x : int) : int = mk ~a:x ~b:x ()
(* lhl-case: all [3]
*)
(* lhl-case: some [5]
*)
(* lhl-case: none [0]
*)
(* lhl-case: pass_some [2]
*)
(* lhl-case: pass_both [2]
*)
(* lhl-case: leap1 [60, 9]
*)
(* lhl-case: leap1 [59, 9]
*)
(* lhl-case: leap2 [4]
*)
(* lhl-case: order [0]
*)
(* lhl-case: order [1]
*)
(* lhl-case: ovf [4611686018427387903]
*)
(* lhl-case: ovf [92233720368547759]
*)
