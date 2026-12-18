-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import OCaml.Semantics.Syntax

@[expose] public section

namespace OCaml
inductive Abrupt where
  | exc (name : String) (args : List Val)
  | stuck (why : String)
  | resource
  | outOfFuel
  deriving Repr, Inhabited
abbrev Env := List (Nat × Val)
/-- The heap (heap slice): block `l` holds the fields of the mutable record or ref at
location `l`; blocks are only appended (no collection: unreachable blocks stay). -/
abbrev Heap := List (List Val)
/-- The run state: the step budget, the heap and the top-level values; `junk` (intconv slice) is
the unspecified contents of unwritten bytes: byte `i` of the buffer at location `l` reads as
`junk l i % 256` when `Bytes.unsafe_to_string` turns a buffer with unwritten bytes into a string
(Base's String.filter does, and reads only the written prefix). A proof about such code holds
for every `junk` (it quantifies over the state); the default is all zeros. -/
structure State where
  steps : Nat
  heap : Heap := []
  globals : List (String × Val) := []
  junk : Nat → Nat → Nat := fun _ _ => 0
  deriving Inhabited
instance : Repr State := ⟨fun s n => reprPrec (s.steps, s.heap, s.globals) n⟩
abbrev M := ExceptT Abrupt (StateM State)
def tick (n : Nat := 1) : M Unit := do
  let s ← get
  if s.steps < n then throw .outOfFuel
  set { s with steps := s.steps - n }

mutual
def bindPat : Pat → Val → Option Env
  | .any, _ => some []
  | .var x, v => some [(x, v)]
  | .int a, .int b => if a == b then some [] else none
  | .bool a, .bool b => if a == b then some [] else none
  | .unit, .unit | .nil, .list [] | .none, .none => some []
  | .some p, .some v => bindPat p v
  | .cons a b, .list (v :: vs) => do
      let x ← bindPat a v
      let y ← bindPat b (.list vs)
      pure (x ++ y)
  | .tuple ps, .tuple vs => bindPats ps vs
  | .ctor a, .ctor b => if a == b then some [] else none
  | .or ps, v => orPat ps v
  | .alias p x, v => do
      let bs ← bindPat p v
      pure ((x, v) :: bs)
  | _, _ => none
/-- Binder-free alternatives (the frontend admits nothing else): the first that matches. -/
def orPat : List Pat → Val → Option Env
  | [], _ => none
  | p :: ps, v => match bindPat p v with
    | some _ => some []
    | none => orPat ps v
def bindPats : List Pat → List Val → Option Env
  | [], [] => some []
  | p :: ps, v :: vs => do
      let x ← bindPat p v
      let y ← bindPats ps vs
      pure (x ++ y)
  | _, _ => none
end

def excPat (p : Pat) (name : String) (args : List Val) : Option Env :=
  match p with
  | .any => some []
  | .exc n ps => if n == name then bindPats ps args else none
  | .var x => some [(x, .exn name args)]
  /- An or-pattern of binder-free exception patterns (strings slice: Base's
  `Not_found_s _ | Stdlib.Not_found`): the first alternative that matches. -/
  | .or ps => if ps.any (fun q => match q with
      | .exc n qs => n == name && (bindPats qs args).isSome
      | .any => true
      | _ => false) then some [] else none
  | _ => none

def bad {α} : M α := throw (.stuck "primitive type/arity mismatch")
/-- A new block holding `vs`; its location. -/
def alloc (vs : List Val) : M Val := do
  let s ← get
  set { s with heap := s.heap ++ [vs] }
  pure (.loc s.heap.length)
/-- Field `i` of the block at `v`. -/
def readField (v : Val) (i : Nat) : M Val := do
  match v with
  | .loc l =>
    match (← get).heap[l]? with
    | some b => match b[i]? with
      | some x => pure x
      | none => throw (.stuck "field outside its block")
    | none => throw (.stuck "dangling location")
  | _ => bad
/-- Overwrite field `i` of the block at `v` with `x`. -/
def writeField (v : Val) (i : Nat) (x : Val) : M Unit := do
  match v with
  | .loc l =>
    let s ← get
    match s.heap[l]? with
    | some b =>
      if i < b.length then set { s with heap := s.heap.set l (b.set i x) }
      else throw (.stuck "field outside its block")
    | none => throw (.stuck "dangling location")
  | _ => bad
/-- Replace the whole block at location `l` (the second step of `allocRec`). -/
def setBlock (l : Nat) (vs : List Val) : M Unit := do
  let s ← get
  if l < s.heap.length then set { s with heap := s.heap.set l vs }
  else throw (.stuck "dangling location")
def failure {α} (s : String) : M α := throw (.exc "Failure" [.message s])
/-- Physical equality where OCaml defines it: two heap locations, or two immediate values
(int, bool, unit, constant constructor, the empty list, `None`). Elsewhere `none`. -/
def physEqV : Val → Val → Option Bool
  | .loc a, .loc b => some (a == b)
  | .int a, .int b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .unit, .unit => some true
  | .ctor a, .ctor b => some (a == b)
  | .none, .none => some true
  | .list [], .list [] => some true
  | _, _ => none
/-! ### Strings, bytes and arrays (strings slice, `--strings`) -/
/-- `Sys.max_string_length` and `Sys.max_array_length` of the pinned 64-bit runtime. -/
def maxStringLength : Int := 2 ^ 57 - 9
def maxArrayLength : Int := 2 ^ 54 - 1
/-- The location and contents of the block `v` names. -/
def block (v : Val) : M (Nat × List Val) := do
  match v with
  | .loc l =>
    match (← get).heap[l]? with
    | some b => pure (l, b)
    | none => throw (.stuck "dangling location")
  | _ => bad
def invalidArg {α} : M α := throw (.exc "Invalid_argument" [.hidden])
/-- Element `i` of an array or byte buffer: outside it, Invalid_argument when `safe`, else a
stuck run (the native code would read out of bounds); an unwritten or frozen byte is stuck. -/
def cellGet (v : Val) (i : Int) (safe : Bool) : M Val := do
  let (_, b) ← block v
  if 0 ≤ i ∧ i < b.length then
    match b[i.toNat]? with
    | some .uninit => throw (.stuck "unwritten byte")
    | some .frozen => throw (.stuck "buffer used after Bytes.unsafe_to_string")
    | some x => pure x
    | none => bad
  else if safe then invalidArg else throw (.stuck "unsafe access out of bounds")
/-- Overwrite element `i` of an array or byte buffer with `x` (bounds as `cellGet`). -/
def cellSet (v : Val) (i : Int) (x : Val) (safe : Bool) : M Unit := do
  let (l, b) ← block v
  if 0 ≤ i ∧ i < b.length then
    match b[i.toNat]? with
    | some .frozen => throw (.stuck "buffer used after Bytes.unsafe_to_string")
    | _ => modify fun s => { s with heap := s.heap.set l (b.set i.toNat x) }
  else if safe then invalidArg else throw (.stuck "unsafe access out of bounds")
/-- The bytes of a fully written buffer. -/
def cellBytes : List Val → Option (List Nat)
  | [] => some []
  | .int z :: cs => if 0 ≤ z ∧ z < 256 then (cellBytes cs).map (z.toNat :: ·) else none
  | _ :: _ => none
/-- The bytes of a buffer from index `i`, an unwritten byte at index `k` read as `junk k % 256`
(intconv slice); a frozen or non-byte cell gives `none`. -/
def cellBytesJ (junk : Nat → Nat) (i : Nat) : List Val → Option (List Nat)
  | [] => some []
  | .int z :: cs => if 0 ≤ z ∧ z < 256 then (cellBytesJ junk (i + 1) cs).map (z.toNat :: ·) else none
  | .uninit :: cs => (cellBytesJ junk (i + 1) cs).map ((junk i % 256) :: ·)
  | _ :: _ => none
/-- `caml_blit_string`: `len` bytes of `src` from `so` into the buffer `dst` from `dO`; any part
outside either (or a negative length) is a stuck run, as is a frozen destination byte. -/
def blitString (src : List Nat) (so : Int) (dst : Val) (dO len : Int) : M Unit := do
  let (l, b) ← block dst
  if 0 ≤ len ∧ 0 ≤ so ∧ so + len ≤ src.length ∧ 0 ≤ dO ∧ dO + len ≤ b.length then
    tick len.toNat
    let seg := (b.drop dO.toNat).take len.toNat
    if seg.any (fun c => match c with | .frozen => true | _ => false) then
      throw (.stuck "buffer used after Bytes.unsafe_to_string")
    let bytes := ((src.drop so.toNat).take len.toNat).map (fun (c : Nat) => Val.int (c : Int))
    let b' := b.take dO.toNat ++ bytes ++ b.drop (dO.toNat + len.toNat)
    modify fun s => { s with heap := s.heap.set l b' }
  else throw (.stuck "caml_blit_string out of bounds")
/-- `%bytes_to_string`: the bytes as a string; the buffer is frozen. An unwritten byte (a
`Bytes.create` buffer not fully written) is the state's `junk` byte for its location and index:
OCaml defines the conversion, the byte's value is unspecified (intconv slice; before, a stuck
run). A frozen byte is a stuck run. -/
def bytesToString (v : Val) : M Val := do
  let (l, b) ← block v
  tick b.length
  let j := (← get).junk l
  match cellBytesJ j 0 b with
  | some bs =>
    modify fun s => { s with heap := s.heap.set l (b.map fun _ => .frozen) }
    pure (.str bs)
  | none => throw (.stuck "Bytes.unsafe_to_string of a buffer with a frozen byte")
/-- `caml_array_blit` (sort slice): see `Prim.arrBlit`. -/
def arrBlit (src : Val) (so : Int) (dst : Val) (dO len : Int) : M Unit := do
  let (_, a) ← block src
  let (l, b) ← block dst
  if 0 ≤ len ∧ 0 ≤ so ∧ so + len ≤ a.length ∧ 0 ≤ dO ∧ dO + len ≤ b.length then
    tick len.toNat
    let seg := (a.drop so.toNat).take len.toNat
    let bad := fun (c : Val) => match c with | .frozen => true | .uninit => true | _ => false
    if seg.any bad || ((b.drop dO.toNat).take len.toNat).any bad then
      throw (.stuck "caml_array_blit on a byte buffer")
    let b' := b.take dO.toNat ++ seg ++ b.drop (dO.toNat + len.toNat)
    modify fun s => { s with heap := s.heap.set l b' }
  else throw (.stuck "caml_array_blit out of bounds")
/-- `caml_string_compare` (sort slice): byte-wise lexicographic order, a proper prefix first;
-1, 0 or 1. -/
def strCompare : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys => if x < y then -1 else if y < x then 1 else strCompare xs ys
/-! ### Integer conversions (intconv slice, `--intconv`) -/
/-- The decimal digits of a natural number, most significant first (`"%d"` / `"%u"`). -/
def decDigits (u : Nat) : List Nat := (Nat.toDigits 10 u).map Char.toNat
/-- `"%d"`: an optional `-`, then the decimal digits of the magnitude. -/
def decBytes (z : Int) : List Nat := (if z < 0 then [45] else []) ++ decDigits z.natAbs
/-- `"%x"`: the lowercase hexadecimal digits of a natural number, no leading zero (`0` is `"0"`). -/
def hexBytes (u : Nat) : List Nat := (Nat.toDigits 16 u).map Char.toNat
/-- runtime/ints.c parse_digit: the value of a hexadecimal digit byte of either case. -/
def digitOf (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87) else none
/-- parse_intnat's digit loop after the first digit, on 64-bit unsigned `res`: `_` skipped, a
non-digit (of `base`) stops it, returning the bytes left; `none` when the value overflows
(`res > threshold` before the multiplication, or the addition wraps). -/
def parseDigits (base : Nat) (res : Nat) : List Nat → Option (Nat × List Nat)
  | [] => some (res, [])
  | c :: cs =>
    if c = 95 then parseDigits base res cs else
    match digitOf c with
    | some d =>
      if d < base then
        if res > (2 ^ 64 - 1) / base then none
        else
          let r := (base * res + d) % 2 ^ 64
          if r < d then none else parseDigits base r cs
      else some (res, c :: cs)
    | none => some (res, c :: cs)
/-- runtime/ints.c parse_sign_and_base: the sign, the base, whether decimal (signed), the rest. A
prefix letter is read only when a byte follows the `0` (the C code reads the terminating NUL). -/
def signBase (s : List Nat) : Int × Nat × Bool × List Nat :=
  let (sign, r) : Int × List Nat := match s with
    | 45 :: r => (-1, r)
    | 43 :: r => (1, r)
    | r => (1, r)
  match r with
  | 48 :: c :: t =>
    if c = 120 ∨ c = 88 then (sign, 16, false, t)
    else if c = 111 ∨ c = 79 then (sign, 8, false, t)
    else if c = 98 ∨ c = 66 then (sign, 2, false, t)
    else if c = 117 ∨ c = 85 then (sign, 10, false, t)
    else (sign, 10, true, r)
  | _ => (sign, 10, true, r)
/-- runtime/ints.c parse_intnat (s, nbits) and caml_int64_of_string (nbits = 64): the value
wrapped into `nbits` bits, `none` where the C code calls caml_failwith. -/
def parseIntnat (nbits : Nat) (s : List Nat) : Option Int :=
  let (sign, base, signed, r) := signBase s
  match r with
  | [] => none
  | c :: cs =>
    match digitOf c with
    | none => none
    | some d =>
      if d < base then
        match parseDigits base d cs with
        | some (res, []) =>
          if signed then
            if sign ≥ 0 ∧ res ≥ 2 ^ (nbits - 1) then none
            else if sign < 0 ∧ res > 2 ^ (nbits - 1) then none
            else some (wrapN nbits (sign * res))
          else if nbits < 64 ∧ res ≥ 2 ^ nbits then none
          else some (wrapN nbits (sign * res))
        | _ => none
      else none
/-- The value of a string of hexadecimal digits (`none` if a byte is not one). -/
def hexValue : List Nat → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => match digitOf c with
    | some d => hexValue cs (16 * acc + d)
    | none => none
/-- The number of bits of `u` (0 for 0). -/
def bitLen (u : Nat) : Nat := if u = 0 then 0 else Nat.log2 u + 1
/-- `Short(tbl, i)` (runtime/lexing.c, little-endian amd64): the signed 16-bit entry `i` of a
lexing table string; `none` outside it. -/
def lexShort (t : List Nat) (i : Int) : Option Int :=
  if 0 ≤ i ∧ 2 * i + 1 < t.length then
    let u := t.getD (2 * i).toNat 0 + 256 * t.getD (2 * i + 1).toNat 0
    some (if u ≥ 32768 then (u : Int) - 65536 else u)
  else none
/-- The lexbuf fields caml_lex_engine reads and writes. -/
structure LexRegs where
  startPos : Int
  currPos : Int
  lastPos : Int
  lastAction : Int
  eofReached : Bool
  deriving Repr, Inhabited
/-- caml_lex_engine's loop (runtime/lexing.c) from `state` (already decoded on reentry), on the
tables `base backtrk dflt trans check` and the buffer bytes `buf` of length `len` (the lexbuf's
lex_buffer_len): `some (.ok r, regs)` returns `r` (an action, or `-state-1` for a refill),
`some (.error (), regs)` is caml_failwith "lexing: empty token", `none` a stuck run (a table or
buffer read outside its string, an unwritten byte, or more iterations than the bound: each
iteration reads a byte or the end-of-input pseudo-character, after which the next one at the
end returns). -/
def lexLoop (base backtrk dflt trans check : List Nat) (buf : List Val) (len : Int) :
    Nat → Int → LexRegs → Option (Except Unit Int × LexRegs)
  | 0, _, _ => none
  | fuel + 1, state, rg => do
    let b ← lexShort base state
    if b < 0 then return (.ok (-b - 1), rg)
    let bt ← lexShort backtrk state
    let rg := if bt ≥ 0 then { rg with lastPos := rg.currPos, lastAction := bt } else rg
    -- at the end of the buffer without the end-of-input condition: the refill return
    if rg.currPos ≥ len ∧ !rg.eofReached then return (.ok (-state - 1), rg)
    let (c, rg) ← (if rg.currPos ≥ len then some (256, rg)
      else match buf[rg.currPos.toNat]? with
        | some (.int c) => if 0 ≤ c ∧ c < 256 ∧ 0 ≤ rg.currPos then some (c, { rg with currPos := rg.currPos + 1 }) else none
        | _ => none : Option (Int × LexRegs))
    let ck ← lexShort check (b + c)
    let state' ← (if ck = state then lexShort trans (b + c) else lexShort dflt state)
    if state' < 0 then
      let rg := { rg with currPos := rg.lastPos }
      if rg.lastAction = -1 then return (.error (), rg) else return (.ok rg.lastAction, rg)
    else
      let rg := if c = 256 then { rg with eofReached := false } else rg
      lexLoop base backtrk dflt trans check buf len fuel state' rg
/-- `caml_lex_engine tbl state lexbuf` (see `lexLoop`). The table is the tuple of Lexing.lex_tables'
strings (lex_base, lex_backtrk, lex_default, lex_trans, lex_check, then the _code tables, unused
by this engine); the lexbuf block's fields are refill_buff, lex_buffer, lex_buffer_len,
lex_abs_pos, lex_start_pos, lex_curr_pos, lex_last_pos, lex_last_action, lex_eof_reached,
lex_mem, lex_start_p, lex_curr_p (lexing.ml's declaration order). On first entry (state >= 0)
lex_last_pos and lex_start_pos are set to lex_curr_pos and lex_last_action to -1; a negative
state is a reentry after a refill. The registers are written back, also when it fails. -/
def lexEngine (tbl : Val) (state : Int) (lb : Val) : M Val := do
  match tbl with
  | .tuple (.str base :: .str backtrk :: .str dflt :: .str trans :: .str check :: _) =>
    let (l, fs) ← block lb
    match fs with
    | [_, bufv, .int len, _, .int sp, .int cp, .int lp, .int la, .bool eof, _, _, _] =>
      let (_, buf) ← block bufv
      let rg : LexRegs := if state ≥ 0 then ⟨cp, cp, cp, -1, eof⟩ else ⟨sp, cp, lp, la, eof⟩
      let st := if state ≥ 0 then state else -state - 1
      tick (len - cp).toNat
      match lexLoop base backtrk dflt trans check buf len ((len - cp).toNat + 3) st rg with
      | none => throw (.stuck "caml_lex_engine outside its tables or buffer")
      | some (r, rg) =>
        let fs' := fs.set 4 (.int rg.startPos) |>.set 5 (.int rg.currPos) |>.set 6 (.int rg.lastPos)
          |>.set 7 (.int rg.lastAction) |>.set 8 (.bool rg.eofReached)
        modify fun s => { s with heap := s.heap.set l fs' }
        match r with
        | .ok v => pure (.int v)
        | .error () => throw (.exc "Failure" [.hidden])
    | _ => bad
  | _ => bad
/-- `caml_blit_bytes` (see `Prim.blitBytes`). -/
def blitBytes (src : Val) (so : Int) (dst : Val) (dO len : Int) : M Unit := do
  let (_, a) ← block src
  let (l, b) ← block dst
  if 0 ≤ len ∧ 0 ≤ so ∧ so + len ≤ a.length ∧ 0 ≤ dO ∧ dO + len ≤ b.length then
    tick len.toNat
    let seg := (a.drop so.toNat).take len.toNat
    let fz := fun (c : Val) => match c with | .frozen => true | _ => false
    if seg.any fz || ((b.drop dO.toNat).take len.toNat).any fz then
      throw (.stuck "buffer used after Bytes.unsafe_to_string")
    let b' := b.take dO.toNat ++ seg ++ b.drop (dO.toNat + len.toNat)
    modify fun s => { s with heap := s.heap.set l b' }
  else throw (.stuck "caml_blit_bytes out of bounds")
def evalPrim (op : Prim) (vs : List Val) : M Val := do
  tick
  match op, vs with
  | .add, [.int a, .int b] => pure (.int (wrap (a + b)))
  | .sub, [.int a, .int b] => pure (.int (wrap (a - b)))
  | .mul, [.int a, .int b] => pure (.int (wrap (a * b)))
  | .div, [.int a, .int b] =>
      if b == 0 then throw (.exc "Division_by_zero" []) else pure (.int (wrap (a.tdiv b)))
  | .mod, [.int a, .int b] =>
      if b == 0 then throw (.exc "Division_by_zero" []) else pure (.int (a.tmod b))
  | .neg, [.int a] => pure (.int (wrap (-a)))
  | .abs, [.int a] => pure (.int (wrap (if a < 0 then -a else a)))
  | .lt, [.int a, .int b] => pure (.bool (a < b))
  | .le, [.int a, .int b] => pure (.bool (a ≤ b))
  | .gt, [.int a, .int b] => pure (.bool (a > b))
  | .ge, [.int a, .int b] => pure (.bool (a ≥ b))
  | .min, [.int a, .int b] => pure (.int (min a b))
  | .max, [.int a, .int b] => pure (.int (max a b))
  | .eq, [a, b] => pure (.bool (a == b))
  | .ne, [a, b] => pure (.bool (!(a == b)))
  | .not, [.bool a] => pure (.bool (!a))
  | .length, [.list vs] => do tick vs.length; pure (.int vs.length)
  | .append, [.list a, .list b] => do tick (a.length + b.length); pure (.list (a ++ b))
  | .rev, [.list vs] => do tick vs.length; pure (.list vs.reverse)
  | .hd, [.list []] => failure "hd"
  | .hd, [.list (v :: _)] => pure v
  | .tl, [.list []] => failure "tl"
  | .tl, [.list (_ :: vs)] => pure (.list vs)
  | .nth, [.list vs, .int n] => do
      if n < 0 then throw (.exc "Invalid_argument" [.message "List.nth"])
      tick (min n.toNat vs.length)
      match vs[n.toNat]? with
      | some v => pure v
      | none => failure "nth"
  | .compare, [.int a, .int b] => pure (.int (if a < b then -1 else if a == b then 0 else 1))
  | .compare, [.str a, .str b] => do tick (min a.length b.length); pure (.int (strCompare a b))
  | .pred, [.int a] => pure (.int (wrap (a - 1)))
  | .succ, [.int a] => pure (.int (wrap (a + 1)))
  | .lsl, [.int a, .int k] =>
      if 0 ≤ k ∧ k ≤ 62 then pure (.int (wrap (a * 2 ^ k.toNat))) else bad
  | .lsr, [.int a, .int k] =>
      if 0 ≤ k ∧ k ≤ 62 then pure (.int (ofU (toU a / 2 ^ k.toNat))) else bad
  | .land, [.int a, .int b] => pure (.int (ofU (toU a &&& toU b)))
  | .lor, [.int a, .int b] => pure (.int (ofU (toU a ||| toU b)))
  | .ident, [v] => pure v
  | .boolToInt, [.bool b] => pure (.int (if b then 1 else 0))
  | .get, [.arr vs, .int i] =>
      if 0 ≤ i ∧ i < vs.length then
        match vs[i.toNat]? with
        | some v => pure v
        | none => bad
      else throw (.exc "Invalid_argument" [.hidden])
  | .get, [.loc l, .int i] => cellGet (.loc l) i true
  | .strLength, [.str bs] => pure (.int bs.length)
  | .strGet, [.str bs, .int i] =>
      if 0 ≤ i ∧ i < bs.length then pure (.int (bs.getD i.toNat 0)) else invalidArg
  | .strUnsafeGet, [.str bs, .int i] =>
      if 0 ≤ i ∧ i < bs.length then pure (.int (bs.getD i.toNat 0))
      else throw (.stuck "unsafe access out of bounds")
  | .bytesCreate, [.int n] =>
      if n < 0 ∨ n > maxStringLength then invalidArg
      else do tick n.toNat; alloc (List.replicate n.toNat .uninit)
  | .bytesLength, [v] => do let (_, b) ← block v; pure (.int b.length)
  | .bytesGet, [v, .int i] => cellGet v i true
  | .bytesUnsafeGet, [v, .int i] => cellGet v i false
  | .bytesSet, [v, .int i, .int c] => do cellSet v i (.int c) true; pure .unit
  | .bytesUnsafeSet, [v, .int i, .int c] => do cellSet v i (.int c) false; pure .unit
  | .blitString, [.str src, .int so, dst, .int dO, .int len] => do
      blitString src so dst dO len; pure .unit
  | .bytesToString, [v] => bytesToString v
  | .makeVect, [.int n, v] =>
      if n < 0 ∨ n > maxArrayLength then invalidArg
      else do tick n.toNat; alloc (List.replicate n.toNat v)
  | .arrLength, [v] => do let (_, b) ← block v; pure (.int b.length)
  | .arrUnsafeGet, [v, .int i] => cellGet v i false
  | .arrUnsafeSet, [v, .int i, x] => do cellSet v i x false; pure .unit
  | .arrSet, [v, .int i, x] => do cellSet v i x true; pure .unit
  | .unsafeChr, [.int c] =>
      if 0 ≤ c ∧ c < 256 then pure (.int c) else throw (.stuck "Char.unsafe_chr of a non-char")
  | .select, [.bool b, x, y] => pure (if b then x else y)
  | .arrBlit, [src, .int so, dst, .int dO, .int len] => do arrBlit src so dst dO len; pure .unit
  | .sext n, [.int a] => pure (.int (wrapN n a))
  | .addN n, [.int a, .int b] => pure (.int (wrapN n (a + b)))
  | .subN n, [.int a, .int b] => pure (.int (wrapN n (a - b)))
  | .mulN n, [.int a, .int b] => pure (.int (wrapN n (a * b)))
  | .negN n, [.int a] => pure (.int (wrapN n (-a)))
  | .landN n, [.int a, .int b] => pure (.int (wrapN n (toUN n a &&& toUN n b : Nat)))
  | .lorN n, [.int a, .int b] => pure (.int (wrapN n (toUN n a ||| toUN n b : Nat)))
  | .lxorN n, [.int a, .int b] => pure (.int (wrapN n (toUN n a ^^^ toUN n b : Nat)))
  | .lslN n, [.int a, .int k] =>
      if 0 ≤ k ∧ k < n then pure (.int (wrapN n (a * 2 ^ k.toNat))) else throw (.stuck "shift amount outside [0, bits)")
  | .lsrN n, [.int a, .int k] =>
      if 0 ≤ k ∧ k < n then pure (.int (wrapN n (toUN n a / 2 ^ k.toNat : Nat))) else throw (.stuck "shift amount outside [0, bits)")
  | .asrN n, [.int a, .int k] =>
      if 0 ≤ k ∧ k < n then pure (.int (a / 2 ^ k.toNat)) else throw (.stuck "shift amount outside [0, bits)")
  | .format n, [.str f, .int a] =>
      if f = [37, 100] ∨ f = [37, 108, 100] ∨ f = [37, 76, 100] ∨ f = [37, 110, 100] then do
        tick 20; pure (.str (decBytes a))
      else if f = [37, 120] ∨ f = [37, 108, 120] ∨ f = [37, 76, 120] ∨ f = [37, 110, 120] then do
        tick 20; pure (.str (hexBytes (toUN n a)))
      else throw (.stuck "format outside the slice")
  | .parseInt n, [.str s] => do
      tick s.length
      match parseIntnat n s with
      | some z => pure (.int z)
      | none => throw (.exc "Failure" [.hidden])
  | .scanHex n, [.str s] => do
      tick s.length
      match s, hexValue s 0 with
      | _ :: _, some v => if v < 2 ^ n then pure (.int (wrapN n v)) else throw (.exc "Scan_failure" [.hidden])
      | _, _ => throw (.stuck "sscanf outside the modelled domain (a non-empty hexadecimal digit string)")
  | .clz n, [.int a] =>
      if n = 63 then pure (.int (63 - bitLen (toUN 63 a) : Nat))
      else if toUN n a = 0 then throw (.stuck "clz of 0 (undefined behaviour)")
      else pure (.int (n - bitLen (toUN n a) : Nat))
  | .lexEngine, [tbl, .int st, lb] => lexEngine tbl st lb
  | .blitBytes, [src, .int so, dst, .int dO, .int len] => do blitBytes src so dst dO len; pure .unit
  | .hiddenStr, _ => pure .hidden
  | .ignore, [_] => pure .unit
  | .physEq, [a, b] => match physEqV a b with
    | some r => pure (.bool r)
    | none => bad
  | .physNe, [a, b] => match physEqV a b with
    | some r => pure (.bool !r)
    | none => bad
  | .fst, [.tuple [a, _]] => pure a
  | .snd, [.tuple [_, b]] => pure b
  | _, _ => bad

/-- The call-depth bound, modelled on both sides: a call made while this many
user calls are active ends the run with `resource`, which no handler catches.
Every call counts, a native tail call too. The oracle runs a depth-counted copy
of the program with the same bound (`Conformance/oracle/oracle.py`, `CALL_DEPTH`),
so both report `RESOURCE` at the same call; neither guesses Stack_overflow. -/
def callDepthLimit : Nat := 256
/-- The bound a program runs at: its own `depthLimit`, else `callDepthLimit`. -/
def Program.limit (P : Program) : Nat := P.depthLimit.getD callDepthLimit
mutual
def eval (P : Program) : Nat → Nat → Env → Expr → M Val
  | 0, _, _, _ => throw .outOfFuel
  | n + 1, d, env, e => do
    tick
    match e with
    | .const v => pure v
    | .var x => match env.lookup x with
        | some v => pure v
        | none => throw (.stuck "unbound identifier")
    | .prim op es => evalPrim op (← evalList P n d env es)
    | .call f es => callFunc P n d f (← evalList P n d env es)
    | .callVal f es => do
        let vs ← evalList P n d env es
        match ← eval P n d env f with
        | .fn name => callFunc P n d name vs
        | .closure name pre post => callFunc P n d name (pre ++ vs ++ post)
        | _ => bad
    | .closure name pre post => do
        let vpost ← evalList P n d env post
        let vpre ← evalList P n d env pre
        pure (.closure name vpre vpost)
    | .cons a b => do
        let tail ← eval P n d env b
        let head ← eval P n d env a
        match tail with
        | .list vs => do tick vs.length; pure (.list (head :: vs))
        | _ => bad
    | .some a => return .some (← eval P n d env a)
    | .tuple es => return .tuple (← evalList P n d env es)
    | .ite c a b => match ← eval P n d env c with
        | .bool true => eval P n d env a
        | .bool false => eval P n d env b
        | _ => bad
    | .and a b => match ← eval P n d env a with
        | .bool true => eval P n d env b
        | .bool false => pure (.bool false)
        | _ => bad
    | .or a b => match ← eval P n d env a with
        | .bool true => pure (.bool true)
        | .bool false => eval P n d env b
        | _ => bad
    | .seq a b => do
        match ← eval P n d env a with
        | .unit => eval P n d env b
        | _ => bad
    | .letIn p a b => do
        let v ← eval P n d env a
        match bindPat p v with
        | some bs => eval P n d (bs ++ env) b
        | none => throw (.stuck "refutable let")
    | .matchWith a cs => do
        let v ← eval P n d env a
        cases P n d env cs (fun p => bindPat p v) (.stuck "partial match")
    | .tryWith a cs => tryCatch (eval P n d env a) fun
        | .exc name args => cases P n d env cs (fun p => excPat p name args) (.exc name args)
        | a => throw a
    | .raise name es => do throw (.exc name (← evalList P n d env es))
    | .assert c file line col => match ← eval P n d env c with
        | .bool true => pure .unit
        | .bool false => throw (.exc "Assert_failure" [.message file, .int line, .int col])
        | _ => bad
    | .alloc es => do alloc (← evalList P n d env es)
    | .allocRec x es body => do
        let l ← alloc []
        let env' := (x, l) :: env
        let vs ← evalList P n d env' es
        match l with
        | .loc i => setBlock i vs
        | _ => bad
        eval P n d env' body
    | .field e i => do readField (← eval P n d env e) i
    | .setField e i v => do
        let x ← eval P n d env v
        let r ← eval P n d env e
        writeField r i x
        pure .unit
    | .raiseVal e => match ← eval P n d env e with
        | .exn name args => throw (.exc name args)
        | _ => bad
    | .matchExc a cs ecs => do
        let r ← tryCatch (do let v ← eval P n d env a; pure (Except.ok v))
          (fun | .exc name args => pure (Except.error (name, args)) | ab => throw ab)
        match r with
        | .ok v => cases P n d env cs (fun p => bindPat p v) (.stuck "partial match")
        | .error (name, args) => cases P n d env ecs (fun p => excPat p name args) (.exc name args)
    | .global name => match (← get).globals.lookup name with
        | some v => pure v
        | none => throw (.stuck "unknown top-level value")
    | .whileLoop c b => do
        match ← eval P n d env c with
        | .bool true => match ← eval P n d env b with
          | .unit => eval P n d env (.whileLoop c b)
          | _ => bad
        | .bool false => pure .unit
        | _ => bad
    | .forLoop x lo hi up b => do
        let vlo ← eval P n d env lo
        let vhi ← eval P n d env hi
        match vlo, vhi with
        | .int a, .int z => forIter P n d env x a z up b
        | _, _ => bad
/-- The iterations of a `for` loop from `i` to `z` (inclusive), `x` bound to each index. -/
def forIter (P : Program) : Nat → Nat → Env → Nat → Int → Int → Bool → Expr → M Val
  | 0, _, _, _, _, _, _, _ => throw .outOfFuel
  | n + 1, d, env, x, i, z, up, b => do
      tick
      if (if up then z < i else i < z) then pure .unit
      else match ← eval P n d ((x, .int i) :: env) b with
        | .unit => forIter P n d env x (if up then i + 1 else i - 1) z up b
        | _ => bad
def evalList (P : Program) : Nat → Nat → Env → List Expr → M (List Val)
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, [] => pure []
  | n + 1, d, env, e :: es => do
      let tail ← evalList P n d env es
      let v ← eval P n d env e
      pure (v :: tail)
def cases (P : Program) : Nat → Nat → Env → List Case → (Pat → Option Env) → Abrupt → M Val
  | 0, _, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, _, [], _, miss => throw miss
  | n + 1, d, env, .mk p g b :: cs, binder, miss => do
      tick
      match binder p with
      | none => cases P n d env cs binder miss
      | some bs =>
          match ← eval P n d (bs ++ env) g with
          | .bool true => eval P n d (bs ++ env) b
          | .bool false => cases P n d env cs binder miss
          | _ => bad
def callFunc (P : Program) : Nat → Nat → String → List Val → M Val
  | 0, _, _, _ => throw .outOfFuel
  | n + 1, d, name, vs => do
      tick
      if d ≥ P.limit then throw .resource
      match P.lookup name with
      | none => throw (.stuck "unknown function")
      | some f =>
          if !(admitsList f.types vs) then throw (.stuck "bad arguments")
          match bindPats f.params vs with
          | none => throw (.stuck "refutable parameter")
          | some env =>
              let v ← eval P n (d + 1) env f.body
              if f.ret.admits v then pure v else throw (.stuck "bad result")
end

/-- Evaluate the top-level values (heap slice) in order, each at call depth 0. -/
def initGlobals (P : Program) (fuel : Nat) : List (String × Expr) → M Unit
  | [] => pure ()
  | (x, e) :: rest => do
      let v ← eval P fuel 0 [] e
      modify fun s => { s with globals := s.globals ++ [(x, v)] }
      initGlobals P fuel rest
/-- A call from state `s` (heap slice: the state after earlier calls): its outcome and the
final state. -/
def runFrom (P : Program) (fuel : Nat) (s : State) (name : String) (vs : List Val) :
    Except Abrupt Val × State :=
  (callFunc P fuel 0 name vs).run.run s
/-- The initial state: the top-level values evaluated, with `steps` steps. -/
def start (P : Program) (fuel steps : Nat) : Except Abrupt Unit × State :=
  (initGlobals P fuel P.inits).run.run { steps := steps }
def run (P : Program) (fuel steps : Nat) (name : String) (vs : List Val) : Except Abrupt Val :=
  ((do initGlobals P fuel P.inits; callFunc P fuel 0 name vs) : M Val).run.run' { steps := steps }
end OCaml
