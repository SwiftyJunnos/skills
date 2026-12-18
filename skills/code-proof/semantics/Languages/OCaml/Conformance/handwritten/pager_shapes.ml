let rec prefix (n : int) (xs : int list) : int list =
  match xs with x :: rest when n > 0 -> x :: prefix (n - 1) rest | _ -> []
let rec suffix (n : int) (xs : int list) : int list =
  if n <= 0 then xs else match xs with [] -> [] | _ :: rest -> suffix (n - 1) rest
let window_after (xs : int list) (pos : int) (width : int) : int list * int option =
  let stop = min (pos + width) (List.length xs) in
  let chunk = prefix (stop - pos) (suffix pos xs) in
  (chunk, if stop < List.length xs then Some (stop + 1) else None)
let window_at (xs : int list) (pos : int) (width : int) : int list * int option =
  let stop = min (pos + width) (List.length xs) in
  let chunk = prefix (stop - pos) (suffix pos xs) in
  (chunk, if stop < List.length xs then Some stop else None)
let rec walk_after (xs : int list) (width : int) (pos : int) (acc : int list) : int list =
  let (chunk, next) = window_after xs pos width in
  let acc = acc @ chunk in
  match next with None -> acc | Some n -> walk_after xs width n acc
let rec walk_at (xs : int list) (width : int) (pos : int) (acc : int list) : int list =
  let (chunk, next) = window_at xs pos width in
  let acc = acc @ chunk in
  match next with None -> acc | Some n -> walk_at xs width n acc
let collect_after (xs : int list) (width : int) : int list =
  if width < 1 then invalid_arg "width";
  walk_after xs width 0 []
let collect_at (xs : int list) (width : int) : int list =
  if width < 1 then invalid_arg "width";
  walk_at xs width 0 []
(* lhl-case: collect_after [[0,1],1]
*)
(* lhl-case: collect_at [[0,1],1]
*)
(* lhl-case: collect_after [[0,1,2,3,4],2]
*)
(* lhl-case: collect_at [[0,1,2,3,4],2]
*)
(* lhl-case: collect_at [[0,1],0]
*)
(* lhl-case: collect_after [[0,1],-1]
*)
(* lhl-case: collect_at [[],3]
*)
(* lhl-case: window_at [[0,1],3,1]
*)
(* lhl-case: window_after [[0,1],4611686018427387903,1]
*)
(* lhl-case: window_at [[0,1],0,4611686018427387903]
*)
(* lhl-case: window_at [[0,1],0,-4611686018427387904]
*)
(* lhl-case: collect_at [[4611686018427387903,-4611686018427387904],1]
*)
