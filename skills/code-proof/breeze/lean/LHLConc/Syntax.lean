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

/-
  LHLConc syntax: TRUSTED; NEVER EDIT TO MAKE A PROOF PASS.

  Basic commands (`BCmd`), concurrent commands (`CCmd`), concurrent
  programs (`CProgram`) and their specifications (`CSpec`).  Definitions
  only: no theorem lives here.  With `LHLConc/Semantics.lean` this is the
  trusted base for concurrent programs; both sit on top of the release's
  `LHL/Core.lean`, which they do not change.

  The grammar (`LANGUAGE.md`, C1):

      bc ::= skip | x := e | g := e | a[e] := e | havoc x | havoc g
           | assert b | assume b | return | return e | call p(ē) | x := call p(ē)
      c  ::= bc | c ; c | if b then c else c | while b do c        (LHL's `Cmd`)
      C  ::= bc | C ; C | if b then C else C | while b do C
           | C ∥ C | ⟨c⟩ | ⟨await b then c⟩                         (`CCmd`)

  `BCmd` is the basic commands, the constructors of `LHL.Cmd` that are
  not `seq`, `ite` or `whileDo`, under the same names.  `CCmd` has them as
  leaves (`basic`), its own sequence, conditional and loop (an `await`, a
  lock, is taken inside loops), and what threads need: parallel
  composition, atomic blocks and a blocking `await`, whose bodies are
  sequential `Cmd`s.  A sequential command is a concurrent one through
  `Cmd.toC`, which maps `seq`/`ite`/`whileDo` to `CCmd`'s and every other
  constructor to a `basic` leaf: each sequential program has one
  representation, and a leaf is a single statement, run in one step
  interleaved with the other threads; a procedure it calls runs the same
  way (`LANGUAGE.md`, C3).

  Ported from Leanified's `LeanifiedHL/Lang/Conc/Syntax.lean` (design,
  not text).  Leanified's `CCom` procedures (`call` of a procedure that
  may synchronise) and `exit` are left out: neither program of this
  library uses them (`concurrency/README.md`).
-/
import LHL.Core

namespace LHL.Conc

open LHL

/-- Basic commands: the constructors of `LHL.Cmd` other than `seq`, `ite`
    and `whileDo`, with the same names and arguments (`BCmd.toCmd`).  Each
    is one step of a thread (`CStep`). -/
inductive BCmd where
  | skip
  | lassign (x : Var) (e : Expr)
  | gassign (gx : GVar) (e : Expr)
  /-- `ga[idx] := val`; faults `writeOutOfBounds` outside `[0, length)`. -/
  | store (ga : GAVar) (idx val : Expr)
  /-- `x` takes any integer. -/
  | havocL (x : Var)
  | havocG (gx : GVar)
  /-- Faults `assertionFailed` when `b` is false. -/
  | assert (b : BExpr)
  /-- No step while `b` is false (`LANGUAGE.md`, C3). -/
  | assume (b : BExpr)
  /-- Leave the procedure (or end the thread) without a value. -/
  | ret
  /-- Leave the procedure with the value of `e`. -/
  | retv (e : Expr)
  /-- Call `p`, discarding any returned value. -/
  | call (p : PName) (args : List Expr)
  /-- `x := p(args)`: faults `noReturnValue` if `p` exits without a value. -/
  | lcall (x : Var) (p : PName) (args : List Expr)
  deriving DecidableEq, Repr, Inhabited

/-- A basic command as the sequential command of the same name. -/
def BCmd.toCmd : BCmd → Cmd
  | .skip => .skip
  | .lassign x e => .lassign x e
  | .gassign gx e => .gassign gx e
  | .store ga idx val => .store ga idx val
  | .havocL x => .havocL x
  | .havocG gx => .havocG gx
  | .assert b => .assert b
  | .assume b => .assume b
  | .ret => .ret
  | .retv e => .retv e
  | .call p args => .call p args
  | .lcall x p args => .lcall x p args

/-- Concurrent commands.  Sequential code is `Cmd.toC` of a `Cmd`. -/
inductive CCmd where
  /-- A basic command: one step, interleaved with the other threads.  A
      call runs the procedure's body the same way. -/
  | basic (c : BCmd)
  | seq (c₁ c₂ : CCmd)
  | ite (b : BExpr) (c₁ c₂ : CCmd)
  | whileDo (b : BExpr) (c : CCmd)
  /-- `c₁ ∥ c₂`: two threads, interleaved; ends when both have ended.
      Each starts with a copy of the parent's locals. -/
  | par (c₁ c₂ : CCmd)
  /-- `⟨c⟩`: `c` runs to its end as one step. -/
  | atomic (c : Cmd)
  /-- `⟨await b then c⟩`: no step while `b` is false; when `b` holds, `c`
      runs to its end in the same step as the test. -/
  | await (b : BExpr) (c : Cmd)
  deriving DecidableEq, Repr, Inhabited

/-- A sequential command as a concurrent one: `seq`, `ite` and `whileDo`
    to `CCmd`'s, every other constructor to the `basic` leaf of the same
    name.  A procedure body runs as `proc.body.toC` (`CStep.call`). -/
def _root_.LHL.Cmd.toC : Cmd → CCmd
  | .skip => .basic .skip
  | .lassign x e => .basic (.lassign x e)
  | .gassign gx e => .basic (.gassign gx e)
  | .store ga idx val => .basic (.store ga idx val)
  | .havocL x => .basic (.havocL x)
  | .havocG gx => .basic (.havocG gx)
  | .assert b => .basic (.assert b)
  | .assume b => .basic (.assume b)
  | .ret => .basic .ret
  | .retv e => .basic (.retv e)
  | .call p args => .basic (.call p args)
  | .lcall x p args => .basic (.lcall x p args)
  | .seq c₁ c₂ => .seq c₁.toC c₂.toC
  | .ite b c₁ c₂ => .ite b c₁.toC c₂.toC
  | .whileDo b c => .whileDo b c.toC

/-- A concurrent program: global scalars, global arrays with their size
    expressions, the sequential procedures its threads may call, the
    locals of `main`, and `main` itself.

    Shared state is the globals and the arrays; every local is private to
    its thread.  `locals` declares the names `main` uses (they start at
    `0`); a thread started by `par` starts with a copy of its parent's
    locals, so these are the names every thread outside a procedure uses.
    Like a procedure's `locals`, the list matters only to
    well-formedness: an undeclared local reads `0` all the same. -/
structure CProgram where
  ints : List GVar
  arrays : List (GAVar × Expr)
  procs : List (PName × Proc)
  locals : List Var
  main : CCmd
  deriving DecidableEq, Repr, Inhabited

/-- The procedure table of a concurrent program. -/
def CProgram.table (P : CProgram) : ProcTable :=
  tableOf P.procs

/-- A concurrent program specification: a precondition on the entry
    state, and a postcondition relating the entry state to the final
    state of `main` (its locals, and the shared state), once every
    thread has ended.  A thread that ends by `ret` or `retv` hands back
    no value: a concurrent program has no return value. -/
structure CSpec where
  pre : Assn
  post : State → State → Prop

end LHL.Conc
