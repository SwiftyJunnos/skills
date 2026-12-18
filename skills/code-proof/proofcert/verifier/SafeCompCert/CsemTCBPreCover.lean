/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.MemoryWf
import CompCert.Cfrontend.Cop
import CompCert.Cfrontend.Csem
import CompCert.Common.EventsRel
import SafeCompCert.NameIdent

/-!
# Domain coverage of a precondition (trusted vocabulary of the coverage check)

Part of the **trusted base** (`docs/TOOLCHAIN.md`, "Trusted base"), definitions only.  Track
PRECOV-B (`docs/calldag/PRECOV.md` §B, journal `docs/calldag/PRECOVB_JOURNAL.md`).

A trusted statement `CSem_fun_spec_holds S p f Pre Post` is only as strong as `Pre`.  The
non-vacuity check (`CsemTCBNonVacuity.CSem_fun_pre_reached`) excludes a `Pre` that no reachable
call satisfies, but a `Pre` holding of a single, simplistic input passes it.
`PreCovers p f Pre D abs` says that **`Pre` accepts every input of a domain `D`** stated in plain
mathematics (a list of C `int`s, a well-formed graph, …), through an abstraction `abs` of the
logical variables of `Pre` (e.g. `x ↦ x.l`, the contents of the array), and that `D` is
**exactly** what `Pre` accepts:

* `covers` — whatever the client's (well-formed) memory `m0`, for every `d ∈ D`, the client can
  allocate fresh blocks and fill them (`AllocStore m0 m`: declare or `malloc` arrays and fill
  them in, without touching `m0` or a `malloc` header; only C-creatable values: no pointer to a
  block that does not exist) and pass arguments that a C call of `f` can pass (`ArgsTyped p f
  args`: cast to the parameter types of the function named `f` in `p`; and, as separate
  conjuncts, not `Vundef` and pointers only into existing blocks, `ValIn`), so that
  `Pre m args x` holds with `abs x = d`;
* `exact` — conversely, whatever satisfies `Pre` (in any memory, with any arguments) lies in `D`:
  `D` cannot be widened beyond what `Pre` accepts (a junk disjunct of `Pre` either is accepted
  honestly by `covers` or makes `D` contain an input `covers` cannot realise);
* `determined` — the abstraction of the logical variables is determined by the memory and the
  arguments: `abs x` is a function of the call, not a ghost chosen freely (otherwise a `Pre`
  leaving `x` unconstrained would "cover" every `d`).

Together, `D` is the image under `abs` of the calls accepted by `Pre`, and every element of it is
realised by an honest call set-up.  What a reader reads is then `D` and `abs` (definitions in a
trusted `CD<Alg>Dom` module), not the memory-level clauses of `Pre` (layout, buffers, distinct
blocks, no wrap-around), which `covers` shows do not restrict the domain.

What it does **not** say (residuals, documented and machine-checked as positive theorems in
`Testing/PreCoverJunk.lean`; `docs/calldag/PRECOV.md` §B):

* **J1 — what `abs` denotes.**  `D` and `abs` alone do not say *which memory* holds the input:
  that is fixed only by the representation clauses of `Pre` (`args_eq`, the arrays and structs
  it describes).  A precondition whose logical list lives in a block the call never reads (the
  argument points to zeros, `x.l` is stored in the next block) passes with the honest domain and
  abstraction (`wrongArray_covers`).  The spec theorem's `Post` speaks about the same `x`, so a
  proved spec is about what `Pre` relates `x` to — read the representation clauses for that.
* **J2 — layouts.**  `covers` exhibits one memory layout per input (fresh distinct blocks at offset
  `0`, built in a fixed order): a `Pre` that also demands offset `0` (`residual_layout`), or that
  the array be the most recently allocated block (`lastBlock_covers`, coverage depending on the
  allocation history), still covers.  Which layouts a statement accepts (pointers into the middle
  of an array, aliasing, distinct blocks vs disjoint ranges, globals) is read in `Pre`.
* **J3 — projections.**  `abs` may forget part of the input (a constant `abs`, or `abs x =
  x.l.length`): `D` then says nothing about the forgotten part; `abs` must be read with `D`
  (`residual_const_abs`; `#pre_covers_check` rejects a domain on `Unit`).
* Reachability: that such a call is reachable in some client (a statement about clients, not
  about `Pre`); necessity of the clauses of `D` (level "necessity", per clause).

Why these memories (checked, not trusted: `SafeCompCert/PreCoverSanity.lean`): at every call
state reachable in a program, the memory is `Mem.Wf` and the arguments are cast to the parameter
types and point only into valid blocks — the conditions `covers` imposes are satisfied by every
real call, so they exclude junk, not real inputs.  Conversely, a set-up builds no `malloc` header
a C program could not (`AllocStore.mallocOwned_exact`, same file: a header built by a set-up holds
the block's true size).
-/

namespace SafeCompCert
namespace CsemTCB

open CompCert

universe u v

/-- **A C-creatable value in memory `m`**: a pointer points into a block of `m`
(`Mem.validBlock m b`, i.e. `b < m.nextblock`; any offset); integers, floats and `Vundef` are
unconstrained.  Rules out dangling pointers to blocks that do not exist. -/
def ValIn (m : Mem) : Val → Prop
  | .Vptr b _ => Mem.validBlock m b = true
  | _ => True

/-- **`m` is a set-up of the client's memory `m0`**: obtained from `m0` by allocating blocks of
realistic size (`Mem.alloc m 0 hi` with `0 ≤ hi ≤ 2^64`: a local variable; `Mem.alloc` never
fails), by `malloc` calls (`ExtcallMallocSem`, the port's semantics of `EF_malloc`, to which the
front end maps every C call of `malloc`: a fresh block `[-8, sz)` whose size header at offset
`-8` holds `sz`; the global environment `ge` is not read by it), and by storing C-creatable
values (`ValIn`) at non-negative offsets (`0 ≤ ofs`: a C store through a pointer `Vptr b o`
writes at `Ptrofs.unsigned o ≥ 0`, so it never reaches a `malloc` header) into blocks that were
not blocks of `m0` (`m0.nextblock ≤ b`): the blocks of `m0` are untouched. -/
inductive AllocStore (m0 : Mem) : Mem → Prop where
  | refl : AllocStore m0 m0
  | alloc {m m' : Mem} {b : Block} (hi : Int) :
      AllocStore m0 m → 0 ≤ hi → hi ≤ 2 ^ 64 → Mem.alloc m 0 hi = (m', b) → AllocStore m0 m'
  | malloc {m m' : Mem} (ge : Senv) (sz : Ptrofs) (v : Val) :
      AllocStore m0 m → ExtcallMallocSem ge [Val.Vptrofs sz] m E0 v m' → AllocStore m0 m'
  | store {m m' : Mem} (chunk : MemoryChunk) (b : Block) (ofs : Int) (v : Val) :
      AllocStore m0 m → m0.nextblock ≤ b → 0 ≤ ofs → ValIn m v →
        Mem.store chunk m b ofs v = some m' → AllocStore m0 m'

/-- **`v` is a value that a cast to the type `ty` can produce** (CompCert's `val_casted`,
`cfrontend/Cop.v`, section `VAL_CASTED`, one constructor per case): for an integer type of size
`sz` and signedness `si`, a `Vint` that `castIntInt sz si` leaves unchanged; for `double`, `float`,
`long`, a `Vfloat`, `Vsingle`, `Vlong`; for a pointer type, a `Vptr` or an integer of the pointer
size (`Vlong` if `Archi.ptr64`, as on the port's x86-64 target, `Vint` otherwise); for `long` if
`Archi.ptr64` (for a 32-bit `int` otherwise), also a `Vptr`; for a `struct` or `union` type, a
`Vptr`; for `void`, any value. -/
inductive ValCasted : Val → CType → Prop where
  | int (sz : Intsize) (si : Signedness) (attr : Attr) (n : I32) :
      castIntInt sz si n = n → ValCasted (.Vint n) (.Tint sz si attr)
  | float (attr : Attr) (n : CFloat) : ValCasted (.Vfloat n) (.Tfloat .F64 attr)
  | single (attr : Attr) (n : CFloat32) : ValCasted (.Vsingle n) (.Tfloat .F32 attr)
  | long (si : Signedness) (attr : Attr) (n : I64) : ValCasted (.Vlong n) (.Tlong si attr)
  | ptr_ptr (b : Block) (ofs : Ptrofs) (ty : CType) (attr : Attr) :
      ValCasted (.Vptr b ofs) (.Tpointer ty attr)
  | int_ptr (n : I32) (ty : CType) (attr : Attr) :
      Archi.ptr64 = false → ValCasted (.Vint n) (.Tpointer ty attr)
  | ptr_int (b : Block) (ofs : Ptrofs) (si : Signedness) (attr : Attr) :
      Archi.ptr64 = false → ValCasted (.Vptr b ofs) (.Tint .I32 si attr)
  | long_ptr (n : I64) (ty : CType) (attr : Attr) :
      Archi.ptr64 = true → ValCasted (.Vlong n) (.Tpointer ty attr)
  | ptr_long (b : Block) (ofs : Ptrofs) (si : Signedness) (attr : Attr) :
      Archi.ptr64 = true → ValCasted (.Vptr b ofs) (.Tlong si attr)
  | struct (id : Ident) (attr : Attr) (b : Block) (ofs : Ptrofs) :
      ValCasted (.Vptr b ofs) (.Tstruct id attr)
  | union (id : Ident) (attr : Attr) (b : Block) (ofs : Ptrofs) :
      ValCasted (.Vptr b ofs) (.Tunion id attr)
  | void (v : Val) : ValCasted v .Tvoid

/-- **The values `vs` are cast to the types `tys`**: the two lists have the same length and each
value is cast (`ValCasted`) to the type at the same position. -/
def ValuesCasted (vs : List Val) (tys : List CType) : Prop :=
  vs.length = tys.length ∧ ∀ vt ∈ vs.zip tys, ValCasted vt.1 vt.2

/-- **The arguments `args` can be passed to the function named `f` of `p`**: the global with the
identifier `NameIdent.ofString f` is a function definition `fd` whose type is
`Tfunction targs tres cc`, and `args` are cast to the parameter types `targs`
(`ValuesCasted`, the list form of CompCert's `Cop.val_casted`: one value per parameter,
an `int` parameter receives a `Vint` normalised by the cast to its size and signedness, a pointer
parameter a `Vptr` (or the 64-bit null `Vlong`), …).  These are exactly the arguments a C call
produces (Csem casts the arguments to the parameter types at the call).  Rules out a wrong
number of arguments and ill-typed arguments; false if `f` does not name a function of `p`. -/
def ArgsTyped (p : CsyntaxProgram) (f : String) (args : List Val) : Prop :=
  ∃ (b : Block) (fd : CFundefC) (targs : List CType) (tres : CType) (cc : CallingConvention),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b ∧
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd ∧
    typeOfFundef fd = .Tfunction targs tres cc ∧
    ValuesCasted args targs

/-- **`Pre` (a precondition of the function named `f` of `p`, logical variables `X`) accepts
exactly the inputs of the domain `D`, through the abstraction `abs`.**

The checked convention (`#pre_covers_check`, `tests/calldag/check_tcb.sh`): every trusted
`CSem_fun_spec_holds S p "<f>" Pre Post` / `CSem_fun_safe S p "<f>" Pre` has a theorem
`PreCovers p "<f>" Pre D abs` with the same `p`, name, `X` and `Pre`, and `D`, `abs` defined in a
trusted `CD<Alg>Dom` module.  (The external specification `S` plays no role in what a
precondition accepts, so it is not a parameter.) -/
structure PreCovers (p : CsyntaxProgram) (f : String) {X : Type u} {α : Type v}
    (Pre : Mem → List Val → X → Prop) (D : α → Prop) (abs : X → α) : Prop where
  /-- Every input of `D` is accepted by `Pre` at an honest call set-up: from every well-formed
  memory `m0` (`Mem.Wf`, the invariants CompCert keeps in its memories; every reachable memory
  satisfies them), a memory `m` set up from `m0` (`AllocStore`), arguments `args` none of which
  is `Vundef` and each pointing (if a pointer) into a block of `m` (`ValIn`) — two conjuncts of
  their own, not part of `ArgsTyped` — and that a C call of `f` can pass (`ArgsTyped`: cast to
  the parameter types), and logical variables `x` satisfy `Pre m args x` with `abs x = d`.  Rules out coverage through arguments no call
  passes (`args = []`), dangling pointers, or memories no C program builds. -/
  covers : ∀ (m0 : Mem), Mem.Wf m0 → ∀ d : α, D d →
    ∃ (m : Mem) (args : List Val) (x : X), AllocStore m0 m ∧
      (∀ v ∈ args, v ≠ .Vundef ∧ ValIn m v) ∧ ArgsTyped p f args ∧ Pre m args x ∧ abs x = d
  /-- `D` contains everything `Pre` accepts (any memory, any arguments): `D` is not wider than
  `Pre`.  With `covers`, `D` is exactly the image of `Pre` under `abs`; rules out a domain
  stated larger than the inputs `Pre` honestly accepts. -/
  exact : ∀ (m : Mem) (args : List Val) (x : X), Pre m args x → D (abs x)
  /-- The abstracted logical variables are determined by the call (memory and arguments): rules
  out ghost variables that `Pre` leaves free (which would "cover" every `d`). -/
  determined : ∀ (m : Mem) (args : List Val) (x x' : X), Pre m args x → Pre m args x' →
    abs x = abs x'

end CsemTCB
end SafeCompCert
