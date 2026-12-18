(* expect-reject: local let rec
*)
let f (x : int) : int = let rec g n = if n = 0 then 0 else g (n-1) in g x
