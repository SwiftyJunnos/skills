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

public import Ptx.Semantics.Syntax

/-!
# The interpreter: the definition of the PTX slice's semantics

Executable. A launch is a grid of `grid × block` threads (`x` dimension only) over a
global memory of disjoint allocations. The slice has no shared memory, barrier or atomic,
so the threads run one after another, each to completion, in launch order (`ctaid`, then
`tid`); the launch is `ub` if one thread writes a byte that another thread reads or writes
(the conflict check), since the order would then be observable. Outcomes: the global
memory after the launch, or an abrupt end: `ub` (an access outside every allocation or
misaligned, a conflict), `stuck` (outside the slice: a divergence whenever it is reached),
`outOfFuel`, or `launch` (the driver refuses the launch: wrong parameters, or a block size
other than `.reqntid`).

## Contraction

`add`, `sub` and `mul` on `f32` without a rounding modifier "may be optimized
aggressively by the code generator, e.g. mul/add sequences with no rounding
modifiers may be optimized to use fused-multiply-add instructions" (the PTX ISA,
"add", "mul"). The semantics models that freedom as a choice: a product computed
by such a `mul` remembers its operands (`St.prods`, by destination register),
`neg` and `mov` pass them on, and an `add` or `sub` without a rounding modifier
whose operand is such a product may use the fused result, `fma` of the product's
operands and the other operand, rounded once, instead of the two roundings.
When both operands are products, either may be fused. Any other freedom the
code generator takes is outside the model: the oracle finds it as a divergence.
The choices come from a reader `Nat → Nat` (the `n`-th choice, modulo the
number of alternatives), as `Core/Interp.lean`'s `choose`; they are numbered
across the whole launch.

## `ex2.approx`

The PTX ISA specifies `ex2.approx.ftz.f32` only up to a 2-ulp bound, so the semantics
takes it as a parameter `ex2 : UInt32 → UInt32` (input bits to result bits). Proofs
assume what they need of it; the oracle measures the GPU's.

## NaN results

The PTX ISA leaves a NaN result unspecified (`Value.lean`), so the semantics takes the
NaN as a parameter too: `nan op args` is the NaN that instruction `op` (its mnemonic)
returns on operands `args` (their bits) when the result is a NaN. A value that is not a
NaN stands for the canonical NaN. The same instruction on the same operands returns the
same NaN; proofs hold for every `nan`, and the harness compares NaN results of
floating-point outputs only up to NaN-ness.
-/

@[expose] public section

namespace Ptx

inductive Abrupt where
  | ub (why : String)
  | stuck (why : String)
  | outOfFuel
  | launch (why : String)
  deriving Repr, BEq, Inhabited

/-- An allocation of global memory: its base address and bytes. -/
structure Alloc where
  base : UInt64
  bytes : Array UInt8
  deriving Repr, Inhabited, BEq

/-- A byte range `[addr, addr + len)` that a thread read or wrote. -/
structure Access where
  addr : Nat
  len : Nat
  write : Bool
  deriving Repr, Inhabited, BEq

/-- What a thread reads but does not change: the choices, `ex2`, the NaN results, the
parameters' bytes and its coordinates. -/
structure Env where
  oracle : Nat → Nat
  ex2 : UInt32 → UInt32
  nan : String → List UInt32 → UInt32
  params : List (List UInt8)
  tid : Nat
  ntid : Nat
  ctaid : Nat
  nctaid : Nat

structure St where
  /-- Register `r`'s value at index `r`, `none` until it is written. -/
  regs : Array (Option Val) := #[]
  /-- At index `r`, the operands of the product of an unmodified `mul.f32` that
  register `r` holds: an `add`/`sub` may fuse it (module comment). -/
  prods : Array (Option (UInt32 × UInt32)) := #[]
  mem : List Alloc := []
  /-- The running thread's accesses, for the conflict check. -/
  log : List Access := []
  /-- Choice points consumed so far in the launch. -/
  tick : Nat := 0
  deriving Inhabited

abbrev M := ExceptT Abrupt (ReaderT Env (StateM St))

/-- A choice among `n > 0` alternatives. -/
def choose (n : Nat) : M Nat := do
  let env ← read
  let s ← get
  set { s with tick := s.tick + 1 }
  pure (env.oracle s.tick % n)

/-- `a` with index `i` set to `x`, extended with `none` as needed. -/
def setGrow (a : Array (Option α)) (i : Nat) (x : Option α) : Array (Option α) :=
  (if i < a.size then a else a ++ Array.replicate (i + 1 - a.size) none).set! i x

def getReg (r : Nat) : M Val := do
  match (← get).regs[r]?.join with
  | some v => pure v
  | none => throw (.stuck s!"register {r} read before it is written")

/-- Write a register; it no longer holds a fusable product. -/
def setReg (r : Nat) (v : Val) : M Unit :=
  modify fun s => { s with regs := setGrow s.regs r (some v),
                           prods := if r < s.prods.size then s.prods.set! r none else s.prods }

def setProd (r : Nat) (ab : UInt32 × UInt32) : M Unit :=
  modify fun s => { s with prods := setGrow s.prods r (some ab) }

def prodOf : Operand → M (Option (UInt32 × UInt32))
  | .reg r => do pure ((← get).prods[r]?.join)
  | _ => pure none

def b32 : Operand → M UInt32
  | .imm32 w => pure w
  | .imm64 _ => throw (.stuck "64-bit immediate where a 32-bit operand is expected")
  | .reg r => do
    match ← getReg r with
    | .b32 w => pure w
    | _ => throw (.stuck s!"register {r}: 32-bit operand expected")

def b64 : Operand → M UInt64
  | .imm64 w => pure w
  | .imm32 _ => throw (.stuck "32-bit immediate where a 64-bit operand is expected")
  | .reg r => do
    match ← getReg r with
    | .b64 w => pure w
    | _ => throw (.stuck s!"register {r}: 64-bit operand expected")

def b16 (r : Nat) : M UInt16 := do
  match ← getReg r with
  | .b16 w => pure w
  | _ => throw (.stuck s!"register {r}: 16-bit operand expected")

def predReg (r : Nat) : M Bool := do
  match ← getReg r with
  | .pred b => pure b
  | _ => throw (.stuck s!"register {r}: predicate expected")

def cmpHolds : Cmp → UInt32 → UInt32 → Bool
  | .eq, a, b => F32.holds .equal a b
  | .ne, a, b => F32.holds .less a b || F32.holds .greater a b
  | .lt, a, b => F32.holds .less a b
  | .le, a, b => F32.holds .lessEqual a b
  | .gt, a, b => F32.holds .greater a b
  | .ge, a, b => F32.holds .greaterEqual a b

def cmpBf16 (c : Cmp) (a b : UInt16) : Bool := cmpHolds c (BF16.bits32 a) (BF16.bits32 b)

/-- Integer comparison of two 64-bit values. -/
def cmpInt (c : Cmp) (signed : Bool) (a b : UInt64) : Bool :=
  let (x, y) : Int × Int :=
    if signed then (a.toInt64.toInt, b.toInt64.toInt) else (a.toNat, b.toNat)
  match c with
  | .eq => x == y | .ne => x != y | .lt => x < y
  | .le => x ≤ y | .gt => x > y | .ge => x ≥ y

def iop64 : IOp → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mulLo, a, b => a * b
  | .mulHiU, a, b => (a.toNat * b.toNat / 2 ^ 64).toUInt64
  | .maxS, a, b => if a.toInt64 ≥ b.toInt64 then a else b
  | .shl, a, b => if b ≥ 64 then 0 else a <<< b
  | .shrU, a, b => if b ≥ 64 then 0 else a >>> b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

def iop32 : IOp → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mulLo, a, b => a * b
  | .mulHiU, a, b => (a.toNat * b.toNat / 2 ^ 32).toUInt32
  | .maxS, a, b => if a.toInt32 ≥ b.toInt32 then a else b
  | .shl, a, b => if b ≥ 32 then 0 else a <<< b
  | .shrU, a, b => if b ≥ 32 then 0 else a >>> b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- `a + b` without a rounding modifier: separately rounded, or fused with a
product operand (module comment). `subtract`: `a - b`. -/
def addOrFuse (subtract : Bool) (a b : Operand) : M UInt32 := do
  let x ← b32 a
  let y ← b32 b
  let n := (← read).nan
  let plain := if subtract then F32.sub (n "sub.f32" [x, y]) x y else F32.add (n "add.f32" [x, y]) x y
  let ng (v : UInt32) := if subtract then F32.neg (n "neg.f32" [v]) v else v
  -- `a = p * q`: `fma(p, q, ±y)`; `b = p * q`: `fma(±p, q, x)`.
  let left := (← prodOf a).map fun (p, q) => F32.fma (n "fma.rn.f32" [p, q, ng y]) p q (ng y)
  let right := (← prodOf b).map fun (p, q) => F32.fma (n "fma.rn.f32" [ng p, q, x]) (ng p) q x
  let alts := plain :: left.toList ++ right.toList
  if alts.length == 1 then pure plain
  else pure (alts.getD (← choose alts.length) plain)

/-! ## Memory -/

def bytesOfNat (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => (n % 256).toUInt8 :: bytesOfNat (n / 256) k

def natOfBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * natOfBytes bs

/-- The allocation holding `[addr, addr + len)`, with its index. -/
def findAlloc (mem : List Alloc) (addr len : Nat) : Option (Nat × Alloc) :=
  (mem.zipIdx.find? fun (a, _) =>
    a.base.toNat ≤ addr && addr + len ≤ a.base.toNat + a.bytes.size).map fun (a, i) => (i, a)

/-- Read `len` bytes at `addr`, which must be `len`-aligned and inside one allocation. -/
def load (addr : UInt64) (len : Nat) : M (List UInt8) := do
  let a := addr.toNat
  if a % len != 0 then throw (.ub s!"{len}-byte load at {a}: misaligned")
  match findAlloc (← get).mem a len with
  | none => throw (.ub s!"{len}-byte load at {a}: outside every allocation")
  | some (_, al) =>
    modify fun s => { s with log := ⟨a, len, false⟩ :: s.log }
    pure ((List.range len).map fun i => al.bytes[a - al.base.toNat + i]!)

/-- Write bytes at `addr`, which must be `bytes.length`-aligned and inside one allocation. -/
def storeBytes (addr : UInt64) (bytes : List UInt8) : M Unit := do
  let a := addr.toNat
  let len := bytes.length
  if a % len != 0 then throw (.ub s!"{len}-byte store at {a}: misaligned")
  match findAlloc (← get).mem a len with
  | none => throw (.ub s!"{len}-byte store at {a}: outside every allocation")
  | some (i, al) =>
    let off := a - al.base.toNat
    let bytes' := bytes.zipIdx.foldl (fun acc (b, j) => acc.set! (off + j) b) al.bytes
    let al' := { al with bytes := bytes' }
    modify fun s => { s with mem := s.mem.set i al', log := ⟨a, len, true⟩ :: s.log }

def wordsOf (bs : List UInt8) : List UInt32 :=
  (List.range (bs.length / 4)).map fun i => (natOfBytes ((bs.drop (4 * i)).take 4)).toUInt32

def paramBytes (p off len : Nat) : M Nat := do
  match (← read).params[p]? with
  | none => throw (.stuck s!"parameter {p} not passed")
  | some bs =>
    if off + len > bs.length then throw (.stuck s!"parameter {p}: read past its end")
    pure (natOfBytes ((bs.drop off).take len))

def sreg : Sreg → Env → Nat
  | .tidX, e => e.tid
  | .ntidX, e => e.ntid
  | .ctaidX, e => e.ctaid
  | .nctaidX, e => e.nctaid

/-! ## Instructions -/

def step : Instr → M Unit
  | .ldParam d p off len => do
    let n ← paramBytes p off len
    if len == 8 then setReg d (.b64 n.toUInt64)
    else if len == 4 then setReg d (.b32 n.toUInt32)
    else throw (.stuck s!"ld.param of {len} bytes")
  | .cvtaGlobal d a => do setReg d (.b64 (← b64 (.reg a)))
  | .movSreg d s => do setReg d (.b32 (sreg s (← read)).toUInt32)
  | .mov d a => do
    let v ← getReg a
    let pr ← prodOf (.reg a)
    setReg d v
    if let some ab := pr then setProd d ab
  | .movImm d v => setReg d v
  | .ibin op w d a b => do
    match w with
    | .w64 =>
      let x ← b64 a
      -- shift amounts are 32-bit operands (the PTX ISA, "shl", "shr")
      let y ← if op == .shl || op == .shrU then do pure (← b32 b).toUInt64 else b64 b
      setReg d (.b64 (iop64 op x y))
    | .w32 => setReg d (.b32 (iop32 op (← b32 a) (← b32 b)))
  | .madLo w d a b c => do
    match w with
    | .w64 => setReg d (.b64 ((← b64 a) * (← b64 b) + (← b64 c)))
    | .w32 => setReg d (.b32 ((← b32 a) * (← b32 b) + (← b32 c)))
  | .mulWideU32 d a b => do
    setReg d (.b64 ((← b32 a).toUInt64 * (← b32 b).toUInt64))
  | .cvtU64U32 d a => do setReg d (.b64 (← b32 a).toUInt64)
  | .cvtU32U64 d a => do setReg d (.b32 (← b64 a).toUInt32)
  | .setpI c sgn d a b => do setReg d (.pred (cmpInt c sgn (← b64 a) (← b64 b)))
  | .unpack lo hi a => do
    let w ← b32 (.reg a)
    setReg lo (.b16 w.toUInt16)
    setReg hi (.b16 (w >>> 16).toUInt16)
  | .pack d lo hi => do
    let l ← b16 lo
    let h ← b16 hi
    setReg d (.b32 ((h.toUInt32 <<< 16) ||| l.toUInt32))
  | .unpack64 lo hi a => do
    let w ← b64 (.reg a)
    if let some r := lo then setReg r (.b32 w.toUInt32)
    if let some r := hi then setReg r (.b32 (w >>> 32).toUInt32)
  | .ldGlobalV4 d0 d1 d2 d3 a => do
    let ws := wordsOf (← load (← b64 (.reg a)) 16)
    for (d, w) in [d0, d1, d2, d3].zip ws do setReg d (.b32 w)
  | .stGlobalV4 a v0 v1 v2 v3 => do
    let addr ← b64 (.reg a)
    let mut bs : List UInt8 := []
    for v in [v0, v1, v2, v3] do bs := bs ++ bytesOfNat (← b32 v).toNat 4
    storeBytes addr bs
  | .stGlobal a off v => do
    let base ← b64 (.reg a)
    storeBytes (UInt64.ofInt ((base.toNat : Int) + off)) (bytesOfNat (← b32 v).toNat 4)
  | .ldGlobal len d a => do
    let n := natOfBytes (← load (← b64 (.reg a)) len)
    if len == 2 then setReg d (.b16 n.toUInt16)
    else if len == 4 then setReg d (.b32 n.toUInt32)
    else if len == 8 then setReg d (.b64 n.toUInt64)
    else throw (.stuck s!"ld.global of {len} bytes")
  | .stGlobal16 a v => do
    storeBytes (← b64 (.reg a)) (bytesOfNat (← b16 v).toNat 2)
  | .fadd rn d a b => do
    if rn then
      let x ← b32 a
      let y ← b32 b
      setReg d (.b32 (F32.add ((← read).nan "add.rn.f32" [x, y]) x y))
    else setReg d (.b32 (← addOrFuse false a b))
  | .fsub rn d a b => do
    if rn then
      let x ← b32 a
      let y ← b32 b
      setReg d (.b32 (F32.sub ((← read).nan "sub.rn.f32" [x, y]) x y))
    else setReg d (.b32 (← addOrFuse true a b))
  | .fmul rn d a b => do
    let x ← b32 a
    let y ← b32 b
    setReg d (.b32 (F32.mul ((← read).nan (if rn then "mul.rn.f32" else "mul.f32") [x, y]) x y))
    unless rn do setProd d (x, y)
  | .ffma d a b c => do
    let x ← b32 a
    let y ← b32 b
    let z ← b32 c
    setReg d (.b32 (F32.fma ((← read).nan "fma.rn.f32" [x, y, z]) x y z))
  | .ffmaRm d a b c => do
    let x ← b32 a
    let y ← b32 b
    let z ← b32 c
    setReg d (.b32 (F32.fmaRm ((← read).nan "fma.rm.f32" [x, y, z]) x y z))
  | .fneg d a => do
    let x ← b32 a
    let pr ← prodOf a
    let n := (← read).nan
    setReg d (.b32 (F32.neg (n "neg.f32" [x]) x))
    if let some (p, q) := pr then setProd d (F32.neg (n "neg.f32" [p]) p, q)
  | .fabs d a => do
    let x ← b32 a
    setReg d (.b32 (F32.abs ((← read).nan "abs.f32" [x]) x))
  | .frcp d a => do
    let x ← b32 a
    setReg d (.b32 (F32.rcp ((← read).nan "rcp.rn.f32" [x]) x))
  | .fsat d a => do setReg d (.b32 (F32.sat (← b32 a)))
  | .fex2 d a => do setReg d (.b32 ((← read).ex2 (← b32 a)))
  | .setp c d a b => do setReg d (.pred (cmpHolds c (← b32 a) (← b32 b)))
  | .setpNan d a b => do
    let x ← b32 a
    let y ← b32 b
    setReg d (.pred (F32.isNaN x || F32.isNaN y))
  | .selp d a b p => do
    let x ← b32 a
    let y ← b32 b
    setReg d (.b32 (if ← predReg p then x else y))
  | .selp16 d a b p => do
    let x ← b16 a
    let y ← b16 b
    setReg d (.b16 (if ← predReg p then x else y))
  | .cvtF32Bf16 d a => do
    let x ← b16 a
    setReg d (.b32 (BF16.toF32 ((← read).nan "cvt.f32.bf16" [x.toUInt32]) x))
  | .cvtBf16x2 d a b => do
    let x ← b32 a
    let y ← b32 b
    let n := (← read).nan
    let hi := BF16.ofF32 (BF16.ofQ (n "cvt.rn.bf16x2.f32" [x])) x
    let lo := BF16.ofF32 (BF16.ofQ (n "cvt.rn.bf16x2.f32" [y])) y
    setReg d (.b32 ((hi.toUInt32 <<< 16) ||| lo.toUInt32))
  | .cvtBf16 d a => do
    let x ← b32 a
    setReg d (.b16 (BF16.ofF32 (BF16.ofQ ((← read).nan "cvt.rn.bf16.f32" [x])) x))
  | .cvtRsBf16x2 d a b r => do
    let x ← b32 a
    let y ← b32 b
    let bits ← b32 r
    let n := (← read).nan
    let hi := BF16.ofF32Rs (BF16.ofQ (n "cvt.rs.satfinite.bf16x2.f32" [x])) (bits >>> 16).toUInt16 x
    let lo := BF16.ofF32Rs (BF16.ofQ (n "cvt.rs.satfinite.bf16x2.f32" [y])) bits.toUInt16 y
    setReg d (.b32 (hi.toUInt32 <<< 16 ||| lo.toUInt32))
  | .setpBf16 c d a b => do setReg d (.pred (cmpBf16 c (← b16 a) (← b16 b)))
  | .absBf16 d a => do
    let x ← b16 a
    setReg d (.b16 (BF16.abs (BF16.ofQ ((← read).nan "abs.bf16" [x.toUInt32])) x))
  | .bra _ _ => pure ()
  | .ret => pure ()

/-- Run one thread from instruction `pc`: one step of fuel per instruction; `ret` ends it. -/
def exec (body : Array Instr) : Nat → Nat → M Unit
  | 0, _ => throw .outOfFuel
  | fuel + 1, pc =>
    match body[pc]? with
    | none => throw (.stuck s!"control reaches the end of the body at {pc} without ret")
    | some .ret => pure ()
    | some (.bra g t) => do
      let taken ← match g with
        | none => pure true
        | some (p, neg) => do pure ((← predReg p) != neg)
      exec body fuel (if taken then t else pc + 1)
    | some i => do step i; exec body fuel (pc + 1)

/-! ## Launch -/

structure Launch where
  grid : Nat
  block : Nat
  /-- Each parameter's bytes, little endian. -/
  params : List (List UInt8)
  mem : List Alloc

def Access.overlaps (a b : Access) : Bool := a.addr < b.addr + b.len && b.addr < a.addr + a.len

/-- Two different threads touch a common byte and one of them writes it. -/
def conflict : List (List Access) → Bool
  | [] => false
  | l :: rest =>
    rest.any (fun l' => l.any fun a => l'.any fun b => (a.write || b.write) && a.overlaps b)
      || conflict rest

/-- Run the threads `cs` (`(ctaid, tid)` pairs) in order, each from fresh registers;
memory and the choice count carry over. Each thread's accesses, in order. -/
def runThreads (body : Array Instr) (fuel : Nat) (base : Env) :
    List (Nat × Nat) → St → Except Abrupt (St × List (List Access))
  | [], s => .ok (s, [])
  | (c, t) :: rest, s =>
    let env := { base with ctaid := c, tid := t }
    match ((exec body fuel 0).run env).run { s with regs := #[], prods := #[], log := [] } with
    | (.error a, _) => .error a
    | (.ok (), s1) =>
      match runThreads body fuel base rest s1 with
      | .error a => .error a
      | .ok (s2, logs) => .ok (s2, s1.log :: logs)

/-- The threads of a launch, in launch order. -/
def threads (L : Launch) : List (Nat × Nat) :=
  (List.range L.grid).flatMap fun c => (List.range L.block).map fun t => (c, t)

/-- Launch kernel `f`: the global memory afterwards and the number of choices made, or
how the launch ended. `fuel` bounds each thread's steps. -/
def launchWith (P : Program) (fuel : Nat) (oracle : Nat → Nat) (ex2 : UInt32 → UInt32)
    (nan : String → List UInt32 → UInt32) (f : String) (L : Launch) :
    Except Abrupt (List Alloc × Nat) :=
  match P.lookup f with
  | none => .error (.stuck s!"no kernel {f}")
  | some k =>
    if k.params.map ParamTy.size != L.params.map List.length then
      .error (.launch s!"kernel {f}: parameter sizes {k.params.map ParamTy.size}")
    else if k.reqntid.any (· != L.block) then
      .error (.launch s!"kernel {f}: block size {L.block}, .reqntid {k.reqntid}")
    else
      let base : Env := { oracle, ex2, nan, params := L.params, tid := 0, ntid := L.block,
                          ctaid := 0, nctaid := L.grid }
      match runThreads k.body.toArray fuel base (threads L) { mem := L.mem } with
      | .error a => .error a
      | .ok (s, logs) =>
        if conflict logs then .error (.ub "two threads access a byte one of them writes")
        else .ok (s.mem, s.tick)

def launch (P : Program) (fuel : Nat) (oracle : Nat → Nat) (ex2 : UInt32 → UInt32)
    (nan : String → List UInt32 → UInt32) (f : String) (L : Launch) :
    Except Abrupt (List Alloc) :=
  (launchWith P fuel oracle ex2 nan f L).map (·.1)

/-- The number of choices a launch makes under the first oracle: the search space of
`Harness.Ptx.search`. -/
def choices (P : Program) (fuel : Nat) (ex2 : UInt32 → UInt32)
    (nan : String → List UInt32 → UInt32) (f : String) (L : Launch) : Nat :=
  match launchWith P fuel (fun _ => 0) ex2 nan f L with
  | .ok (_, n) => n
  | .error _ => 0

end Ptx
