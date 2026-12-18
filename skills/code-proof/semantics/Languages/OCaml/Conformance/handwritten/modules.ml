(* lhl-slice: window,quad,ops,cmp,ps,use_apply,divs
*)
module Cmp = struct
  let compare (a : int) (b : int) : int = compare a b
  let equal (a : int) (b : int) : bool = a = b
  module Inner = struct
    let twice (x : int) : int = x + x
  end
  let quad (x : int) : int = Inner.twice (Inner.twice x)
end
type year = int
let compare = Cmp.compare
let equal = Cmp.equal
let ( > ) x y = compare x y = 1
let ( >= ) x y = compare x y > -1
let ( < ) x y = compare x y = -1
let ( <= ) x y = compare x y < 1
let ( <?> ) c (ord, x, y) = if c = 0 then ord x y else c
let cmp3 (y1, m1, d1) (y2, m2, d2) = compare y1 y2 <?> (compare, m1, m2) <?> (compare, d1, d2)
let lt3 d1 d2 = cmp3 d1 d2 < 0
let window (y : year) (m : int) (d : int) : bool = lt3 (-4713, 12, 31) (y, m, d) && lt3 (y, m, d) (3268, 1, 23)
let quad (x : int) : int = let q = Cmp.quad x in q + Cmp.Inner.twice 0
let ops (a : int) (b : int) : bool * bool * bool * bool * bool =
  let g = a > b in let ge = a >= b in let l = a < b in let le = a <= b in let e = equal a b in
  (g, ge, l, le, e)
let cmp (a : int) (b : int) : int = compare a b
let ps (x : int) : int * int = (pred x, succ x)
let apply2 (f : int -> int -> int) (a : int) (b : int) : int = f a b
let use_apply (a : int) (b : int) : int = let x = apply2 Cmp.compare a b in 2 * x + apply2 compare b a
let divs (y : int) (m : int) : int * int = (y + (m - 1) / 12, (m - 1) mod 12 + 1)
(* lhl-case: window [-4712,1,-5]
*)
(* lhl-case: window [-4713,12,31]
*)
(* lhl-case: window [-4713,12,32]
*)
(* lhl-case: window [3268,1,22]
*)
(* lhl-case: window [3268,1,23]
*)
(* lhl-case: window [3268,0,54]
*)
(* lhl-case: window [2000,13,-400]
*)
(* lhl-case: quad [5]
*)
(* lhl-case: quad [-4611686018427387904]
*)
(* lhl-case: ops [1,2]
*)
(* lhl-case: ops [2,2]
*)
(* lhl-case: ops [3,2]
*)
(* lhl-case: ops [-4611686018427387904,4611686018427387903]
*)
(* lhl-case: cmp [4611686018427387903,-4611686018427387904]
*)
(* lhl-case: cmp [0,0]
*)
(* lhl-case: cmp [-1,0]
*)
(* lhl-case: ps [0]
*)
(* lhl-case: ps [-4611686018427387904]
*)
(* lhl-case: ps [4611686018427387903]
*)
(* lhl-case: use_apply [1,2]
*)
(* lhl-case: use_apply [7,7]
*)
(* lhl-case: divs [2000,0]
*)
(* lhl-case: divs [2000,-13]
*)
(* lhl-case: divs [2000,25]
*)
(* lhl-case: divs [2000,-4611686018427387904]
*)
