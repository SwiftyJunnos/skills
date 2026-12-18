let rec depth (n : int) (a : int) : int =
  if n <= 0 then a else let r = depth (n-1) (a+1) in r + 1
let rec tail (n : int) (a : int) : int =
  if n <= 0 then a else tail (n-1) (a+1)
let names (_lhl_unused : int) : int =
  let min = 5 in
  let max = min + 1 in max
(* lhl-case: depth [254,0]
*)
(* lhl-case: tail [254,0]
*)
(* lhl-case: names [0]
*)
