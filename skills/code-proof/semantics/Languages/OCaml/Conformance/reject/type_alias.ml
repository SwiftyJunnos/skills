(* expect-reject: Ptyp_alias
*)
let f (x : (int as 'a)) : 'a = x
