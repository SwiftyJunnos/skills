(* lhl-extended
*)
(* lhl-closures
*)
(* lhl-adt
*)
(* lhl-heap
*)
(* --heap: mutable records and refs on a heap, evaluation order of
   allocation and assignment, recursive records, physical equality, as-patterns,
   exceptions as values (re-raise, match with exception cases), top-level values computed
   once, heap effects that survive an exception, a cyclic doubly linked list and a
   union-find with path compression (the shapes of Core's Doubly_linked and Union_find). *)
exception Boom of int
exception Other
type cell = { mutable v : int; tag : int }
type node = { mutable value : int; mutable prev : node; mutable next : node }
type uf = { mutable parent : link }
and link = Inner of uf | Root of root
and root = { mutable rank : int; mutable data : int }

let counter = ref 0
let bump () = counter := !counter + 1; !counter
let log = ref []
let note (x : int) = log := x :: !log

(* refs *)
let ref_basic (x : int) : int = let r = ref x in r := !r * 2 + 1; !r
let ref_alias (x : int) : int = let r = ref x in let s = r in s := 7; !r + x
let ref_two (x : int) : int = let r = ref x in let s = ref x in s := 7; !r + !s
(* evaluation order of an assignment: the value, then the target *)
let set_order (x : int) : int list =
  log := [];
  let r = ref 0 in
  (note 1; r) := (note 2; x);
  note !r; !log
let field_order (x : int) : int list =
  log := [];
  let c = { v = 0; tag = 1 } in
  (note 1; c).v <- (note 2; x + c.tag);
  note c.v; !log
(* evaluation order of allocation: fields right to left *)
let alloc_order (x : int) : int list =
  log := [];
  let c = { v = (note 1; x); tag = (note 2; 3) } in
  note (c.v + c.tag); !log
let cell_read (x : int) : int = let c = { v = x; tag = 10 } in c.v <- c.v + c.tag; c.v * 100 + c.tag
(* physical equality *)
let phys (x : int) : bool * bool * bool * bool =
  let a = ref x in let b = ref x in let c = a in
  (a == b, a == c, a != b, !a = !b)
let phys_int (x : int) : bool * bool = (x == 3, x != 3)
(* recursive records *)
let make (x : int) = let rec n = { value = x; prev = n; next = n } in n
let self_loop (x : int) : bool * bool * int = let n = make x in (n.next == n, n.prev == n, n.value)
(* a cyclic doubly linked list *)
let insert_after (t : node) (x : int) =
  let n = { value = x; prev = t; next = t.next } in
  t.next.prev <- n; t.next <- n; n
let unlink (n : node) =
  n.prev.next <- n.next; n.next.prev <- n.prev; n.next <- n; n.prev <- n
let rec to_list_from (first : node) (n : node) (acc : int list) : int list =
  if n.next == first then List.rev (n.value :: acc) else to_list_from first n.next (n.value :: acc)
let rec back_from (first : node) (n : node) (acc : int list) : int list =
  if n.prev == first then List.rev (n.value :: acc) else back_from first n.prev (n.value :: acc)
let rec build (t : node) (xs : int list) = match xs with [] -> () | x :: r -> build (insert_after t x) r
let dll (xs : int list) (k : int) : int list * int list =
  let h = make 0 in
  build h xs;
  let rec drop n k = if k = 0 then n else drop n.next (k - 1) in
  let victim = drop h.next k in
  if victim != h then unlink victim;
  (to_list_from h h [], back_from h h [])
(* union-find with path compression and as-patterns *)
let rec iter f l = match l with [] -> () | x :: r -> f x; iter f r
let create (x : int) = { parent = Root { rank = 0; data = x } }
let rec compress t ~inner_node ~inner ~descendants =
  match t.parent with
  | Root r -> iter (fun t -> t.parent <- inner_node) descendants; t, r
  | Inner t' as node -> compress t' ~inner_node:node ~inner:t ~descendants:(inner :: descendants)
let representative t =
  match t.parent with
  | Root r -> t, r
  | Inner t' as node -> compress t' ~inner_node:node ~inner:t ~descendants:[]
let root t = match t.parent with Root r -> r | _ -> snd (representative t)
let union t1 t2 =
  let t1, r1 = representative t1 in
  let t2, r2 = representative t2 in
  if r1 == r2 then ()
  else if r1.rank < r2.rank then t1.parent <- Inner t2
  else (t2.parent <- Inner t1; if r1.rank = r2.rank then r1.rank <- r1.rank + 1)
let depth t = let rec go t d = match t.parent with Root _ -> d | Inner t -> go t (d + 1) in go t 0
let uf (a : int) (b : int) (c : int) : bool * bool * int * int * int =
  let x = create a and y = create b and z = create c and w = create 0 in
  union x y; union z w; union y w;
  let d0 = depth w in
  let same = root x == root w and diff = root x == root (create 5) in
  (same, diff, (root z).data, d0, depth w)
(* exceptions as values *)
let guarded (r : int ref) (f : int -> int) (x : int) : int =
  r := !r + 1;
  match f x with
  | exception e -> r := !r - 10; raise e
  | v -> r := !r - 1; v
let risky (x : int) : int = if x < 0 then raise (Boom x) else if x = 0 then raise Other else x * 2
let reraise (x : int) : int * int =
  let r = ref 100 in
  let v = try guarded r risky x with Boom n -> n * 1000 | Other -> 7 in
  (v, !r)
let sel (x : int) : int =
  match risky x with
  | exception Boom n -> n - 1
  | 4 -> 40
  | v -> v + 1
let sel_escape (x : int) : int = try sel x with Other -> 99
let body_not_handled (x : int) : int =
  try (match risky x with exception Boom _ -> 1 | v -> if v > 10 then raise (Boom v) else v)
  with Boom n -> n + 500
let try_reraise (x : int) : int = try (try risky x with e -> raise e) with Boom n -> n | Other -> -1
(* heap effects persist through an exception *)
let effects_kept (x : int) : int = let r = ref 0 in (try r := x; ignore (risky (-x)) with Boom _ -> ()); !r
(* a top-level value computed once per run *)
let shared = create 42
let once (x : int) : int * int * int = let a = bump () in let b = bump () in (a, b, (root shared).data + x)
let counter_fresh (x : int) : int = counter := !counter + x; !counter
let first_val = bump ()
let second_val = bump ()
let init_order (x : int) : int * int * int = (first_val, second_val, bump () + x)

(* lhl-case: ref_basic [5]
*)
(* lhl-case: ref_alias [3]
*)
(* lhl-case: ref_two [3]
*)
(* lhl-case: set_order [9]
*)
(* lhl-case: field_order [9]
*)
(* lhl-case: alloc_order [4]
*)
(* lhl-case: cell_read [6]
*)
(* lhl-case: phys [1]
*)
(* lhl-case: phys_int [3]
*)
(* lhl-case: phys_int [4]
*)
(* lhl-case: self_loop [8]
*)
(* lhl-case: dll [[1,2,3,4], 0]
*)
(* lhl-case: dll [[1,2,3,4], 2]
*)
(* lhl-case: dll [[1,2,3,4], 4]
*)
(* lhl-case: dll [[1,2,3,4], 5]
*)
(* lhl-case: dll [[], 0]
*)
(* lhl-case: dll [[7], 1]
*)
(* lhl-case: uf [1, 2, 3]
*)
(* lhl-case: reraise [5]
*)
(* lhl-case: reraise [-3]
*)
(* lhl-case: reraise [0]
*)
(* lhl-case: sel [2]
*)
(* lhl-case: sel [-2]
*)
(* lhl-case: sel [3]
*)
(* lhl-case: sel_escape [0]
*)
(* lhl-case: body_not_handled [8]
*)
(* lhl-case: body_not_handled [-8]
*)
(* lhl-case: body_not_handled [2]
*)
(* lhl-case: try_reraise [-4]
*)
(* lhl-case: try_reraise [0]
*)
(* lhl-case: effects_kept [6]
*)
(* lhl-case: once [1]
*)
(* lhl-case: init_order [10]
*)
(* lhl-case: counter_fresh [3]
*)
(* lhl-case: counter_fresh [4]
*)
