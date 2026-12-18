(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* Algebraic data types (--adt, Base's map.ml): parameterised variants with inline records
   and tuple arguments, constant constructors beside them, nested and or-patterns over them,
   guards, recursion, polymorphic functions taking a comparison function value,
   parameterised records, evaluation order of constructor arguments, the call-depth bound. *)
type ('k, 'v) t =
  | Empty
  | Leaf of { key : 'k; data : 'v }
  | Node of { left : ('k, 'v) t; key : 'k; data : 'v; right : ('k, 'v) t; height : int }
type 'a wl = { tree : 'a; length : int }
type shape = Dot | Circle of int | Rect of int * int | Tri of { a : int; b : int; c : int }
type signed = Pos of int | Neg of int
exception A
exception B of int
let height = function
  | Empty -> 0
  | Leaf _ -> 1
  | Node { left = _; key = _; data = _; right = _; height = h } -> h
let create l x d r =
  let hl = height l and hr = height r in
  if hl = 0 && hr = 0 then Leaf { key = x; data = d }
  else Node { left = l; key = x; data = d; right = r; height = (if hl >= hr then hl + 1 else hr + 1) }
let bal l x d r =
  let hl = height l in
  let hr = height r in
  if hl > hr + 2 then (
    match l with
    | Empty -> invalid_arg "bal"
    | Leaf _ -> assert false
    | Node { left = ll; key = lv; data = ld; right = lr; height = _ } ->
      if height ll >= height lr then create ll lv ld (create lr x d r)
      else (
        match lr with
        | Empty -> invalid_arg "bal"
        | Leaf { key = lrv; data = lrd } -> create (create ll lv ld Empty) lrv lrd (create Empty x d r)
        | Node { left = lrl; key = lrv; data = lrd; right = lrr; height = _ } ->
          create (create ll lv ld lrl) lrv lrd (create lrr x d r)))
  else if hr > hl + 2 then (
    match r with
    | Empty -> invalid_arg "bal"
    | Leaf _ -> assert false
    | Node { left = rl; key = rv; data = rd; right = rr; height = _ } ->
      if height rr >= height rl then create (create l x d rl) rv rd rr
      else (
        match rl with
        | Empty -> invalid_arg "bal"
        | Leaf { key = rlv; data = rld } -> create (create l x d Empty) rlv rld (create Empty rv rd rr)
        | Node { left = rll; key = rlv; data = rld; right = rlr; height = _ } ->
          create (create l x d rll) rlv rld (create rlr rv rd rr)))
  else create l x d r
let rec add t ~length ~key:x ~data ~compare_key =
  match t with
  | Empty -> { tree = Leaf { key = x; data }; length = length + 1 }
  | Leaf { key = v; data = d } ->
    let c = compare_key x v in
    if c = 0 then { tree = Leaf { key = x; data }; length }
    else if c < 0 then { tree = Node { left = Leaf { key = x; data }; key = v; data = d; right = Empty; height = 2 }; length = length + 1 }
    else { tree = Node { left = Empty; key = v; data = d; right = Leaf { key = x; data }; height = 2 }; length = length + 1 }
  | Node { left = l; key = v; data = d; right = r; height = h } ->
    let c = compare_key x v in
    if c = 0 then { tree = Node { left = l; key = x; data; right = r; height = h }; length }
    else if c < 0 then (
      let { tree = l; length } = add l ~length ~key:x ~data ~compare_key in
      { tree = bal l v d r; length })
    else (
      let { tree = r; length } = add r ~length ~key:x ~data ~compare_key in
      { tree = bal l v d r; length })
let rec min_elt = function
  | Empty -> None
  | Leaf { key = k; data = d } -> Some (k, d)
  | Node { left = Empty; key = k; data = d; right = _; height = _ } -> Some (k, d)
  | Node { left = l; key = _; data = _; right = _; height = _ } -> min_elt l
let rec find t x ~compare_key =
  match t with
  | Empty -> None
  | Leaf { key = v; data = d } -> if compare_key x v = 0 then Some d else None
  | Node { left = l; key = v; data = d; right = r; height = _ } ->
    let c = compare_key x v in
    if c = 0 then Some d else find (if c < 0 then l else r) x ~compare_key
let rec fold t ~init:accu ~f =
  match t with
  | Empty -> accu
  | Leaf { key = v; data = d } -> f ~key:v ~data:d accu
  | Node { left = l; key = v; data = d; right = r; height = _ } ->
    fold ~f r ~init:(f ~key:v ~data:d (fold ~f l ~init:accu))
let rec to_list (t : (int, int) t) (acc : int list) : int list =
  match t with
  | Empty -> acc
  | Leaf { key; data } -> key :: data :: acc
  | Node { left; key; data; right; height = _ } -> to_list left (key :: data :: to_list right acc)
let small = function Empty | Leaf _ -> true | Node _ -> false
let rec heights_ok = function
  | Empty | Leaf _ -> true
  | Node { left; key = _; data = _; right; height } ->
    let hl = height_of left and hr = height_of right in
    abs (hl - hr) <= 2 && height = (if hl >= hr then hl else hr) + 1 && heights_ok left && heights_ok right
and height_of t = height t
let cmp (a : int) (b : int) = if a < b then -1 else if a > b then 1 else 0
let rev_cmp (a : int) (b : int) = cmp b a
let build_with compare_key (xs : int list) =
  let rec go acc xs = match xs with
    | [] -> acc
    | x :: r ->
      let { tree; length } = acc in
      go (add tree ~length ~key:x ~data:(x * 10) ~compare_key) r in
  go { tree = Empty; length = 0 } xs
(* Entry points (int boundary). *)
let build (xs : int list) : int list =
  let { tree; length } = build_with cmp xs in
  length :: height tree :: to_list tree []
let build_rev (xs : int list) : int list =
  let { tree; length = _ } = build_with rev_cmp xs in to_list tree []
let balanced (xs : int list) : bool = let { tree; length = _ } = build_with cmp xs in heights_ok tree
let lookup (xs : int list) (k : int) : int option =
  let { tree; length = _ } = build_with cmp xs in find tree k ~compare_key:cmp
let minimum (xs : int list) : int =
  let { tree; length = _ } = build_with cmp xs in
  match min_elt tree with None -> -1 | Some (k, d) -> k + d
let sum (xs : int list) (bias : int) : int =
  let { tree; length = _ } = build_with cmp xs in
  fold tree ~init:0 ~f:(fun ~key ~data acc -> acc * 3 + key + data + bias)
let is_small (xs : int list) : bool = let { tree; length = _ } = build_with cmp xs in small tree
let area (k : int) (x : int) (y : int) : int =
  let s = if k = 0 then Dot else if k = 1 then Circle x else if k = 2 then Rect (x, y) else Tri { a = x; b = y; c = x + y } in
  match s with
  | Dot -> 0
  | Circle r when r < 0 -> -1
  | Circle r -> 3 * r * r
  | Rect (w, h) -> w * h
  | Tri { a; b = _; c } -> a * c
let order (x : int) : int =
  match Rect ((if x = 0 then raise A else 1), (if x <= 1 then raise (B x) else 2)) with
  | Rect (a, b) -> a + b
  | _ -> 0
let order_inline (x : int) : int =
  match Tri { a = (if x = 0 then raise A else 1); b = 2; c = (if x <= 1 then raise (B x) else 3) } with
  | Tri { a; b; c } -> a + b + c
  | _ -> 0
let wl_order (x : int) : int =
  let { tree; length } = { tree = (if x = 0 then raise A else Empty); length = (if x <= 1 then raise (B x) else 5) } in
  height tree + length
let catch (x : int) : int =
  try order x with A -> 100 | B n -> 200 + n
let opt_tree (x : int) : int =
  let o = if x > 0 then Some (Leaf { key = x; data = x }) else None in
  match o with None -> 0 | Some Empty -> 1 | Some (Leaf { key; data = _ }) -> key | Some (Node _) -> 2
let signed_abs (x : int) : int =
  let v = if x >= 0 then Pos x else Neg x in
  match v with Pos n -> n * 2 | Neg n -> - n
let let_and (x : int) : int =
  let a = (if x = 0 then raise A else x) and b = (if x <= 1 then raise (B x) else x + 1) in
  let x = a and a = b in x * 100 + a
(* A degenerate (list-like) tree:
   the recursion depth follows its length. *)
let rec spine n acc = if n = 0 then acc else spine (n - 1) (Node { left = acc; key = n; data = n; right = Empty; height = n })
let rec depth = function Empty -> 0 | Leaf _ -> 1 | Node { left; key = _; data = _; right = _; height = _ } -> 1 + depth left
let spine_depth (n : int) : int = depth (spine n Empty)
(* lhl-case: build [[3,1,2,5,4]]
*)
(* lhl-case: build [[]]
*)
(* lhl-case: build [[7]]
*)
(* lhl-case: build [[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]]
*)
(* lhl-case: build [[20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]]
*)
(* lhl-case: build [[5,5,5,1,1,9,-4611686018427387904,4611686018427387903,0]]
*)
(* lhl-case: build [[10,2,30,4,50,6,70,8,90,1,3,5,7,9,11,13,15,60,40,20]]
*)
(* lhl-case: build_rev [[3,1,2,5,4,8,6]]
*)
(* lhl-case: balanced [[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]]
*)
(* lhl-case: balanced [[50,1,49,2,48,3,47,4,46,5,45,6,44,7,43,8]]
*)
(* lhl-case: lookup [[3,1,2,5,4],5]
*)
(* lhl-case: lookup [[3,1,2,5,4],6]
*)
(* lhl-case: lookup [[],0]
*)
(* lhl-case: minimum [[3,1,2,5,4]]
*)
(* lhl-case: minimum [[]]
*)
(* lhl-case: minimum [[9]]
*)
(* lhl-case: sum [[3,1,2,5,4],7]
*)
(* lhl-case: sum [[4611686018427387903,1],1]
*)
(* lhl-case: is_small [[1]]
*)
(* lhl-case: is_small [[1,2]]
*)
(* lhl-case: is_small [[]]
*)
(* lhl-case: area [0,3,4]
*)
(* lhl-case: area [1,3,4]
*)
(* lhl-case: area [1,-3,4]
*)
(* lhl-case: area [2,3,4]
*)
(* lhl-case: area [3,3,4]
*)
(* lhl-case: order [0]
*)
(* lhl-case: order [1]
*)
(* lhl-case: order [2]
*)
(* lhl-case: order_inline [0]
*)
(* lhl-case: order_inline [1]
*)
(* lhl-case: order_inline [5]
*)
(* lhl-case: wl_order [0]
*)
(* lhl-case: wl_order [1]
*)
(* lhl-case: wl_order [2]
*)
(* lhl-case: catch [0]
*)
(* lhl-case: catch [1]
*)
(* lhl-case: catch [3]
*)
(* lhl-case: opt_tree [0]
*)
(* lhl-case: opt_tree [7]
*)
(* lhl-case: spine_depth [100]
*)
(* lhl-case: spine_depth [200]
*)
(* lhl-case: spine_depth [300]
*)
(* lhl-case: let_and [0]
*)
(* lhl-case: let_and [1]
*)
(* lhl-case: let_and [4]
*)
(* lhl-case: signed_abs [5]
*)
(* lhl-case: signed_abs [-5]
*)
