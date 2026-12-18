/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcOutput

/-!
# `printf` as a family entry

C11 7.21.6.3: `int printf(const char *format, ...)` writes to `stdout` under
control of the string `format`; it returns the number of characters
transmitted.

**Signatures.**  `printf` is variadic.  The x86-64 frontend turns each call
into `Ebuiltin (EF_external "printf" sg)`, where `sg` lists the *actual*
(promoted) argument types, with `cc_vararg = Some 1`, e.g.
`(sig (xptr xint) xint (cc (some 1) f f))` for `printf("%d", x)`.  No single
exact table entry can cover these calls; `printfFam` is a
`LibcExtSpec.FamSpec` that accepts the signatures `printfAccepts`:

* `sig_args = xptr :: rest` with every type of `rest` in `{xint, xlong,
  xptr}` (the types the formatter consumes); a `double` or other argument
  makes the signature unaccepted, hence stuck;
* `sig_res = xint`, `cc_vararg = Some 1`, `cc_unproto = false`,
  `cc_structret = false`.

**The supported subset** (fixed by the census of the onboarding corpus):

* conversions `%d %i %u %x %X %o %c %s` and `%%`;
* length modifiers `hh h l ll z j t` on `d i u x X o` (none on `c`, `s`);
* flags `-` and `0` (any number, any order; `0` not on `c`, `s`; `-`
  overrides `0`, C11 7.21.6.1p6);
* a width, as decimal digits (at most `INT_MAX`) or `*`.  A `*` width takes
  an `int` argument before the converted value; a negative value means flag
  `-` with the absolute value as width (C11 7.21.6.1p5).

Anything else after a `%` has no transition (stuck): a precision (`.`), the
flags `+`, space and `#`, `%p`, `%n`, the floating conversions, `%lc`/`%ls`,
positional arguments (`%1$d`), a `%` at the end of the format, `%5%`.

**Argument classes** (x86-64: `long`, `size_t`, `intmax_t`, `ptrdiff_t` are
64 bits).  `d i u x X o` without a length modifier or with `hh`/`h`, `c` and
a `*` width consume a `Vint`; with `l ll z j t` a `Vlong`; `s` a `Vptr`
pointing to a readable NUL-terminated string (`CStr`, read up to its
terminator).  `hh`/`h` convert the `int` to `(signed|unsigned) char` /
`short` first (C11 7.21.6.1p7); `c` writes `(unsigned char)` of the `int`.
Any other argument (a wrong class, a `Vundef`, a null or dangling pointer
for `%s`, a missing argument) has no transition.  Arguments left over after
the format is exhausted are ignored (C11 7.21.6.1p2).

**Semantics.**  `PrintfSem = LibcOutput.OutputSem byteCount PrintfOut`: the
first argument is `Vptr b ofs` holding the format (`CStr`); `scanFmt` splits
it into tokens (literal bytes and conversion specifications); the relation
`Fmt m toks args out` writes `out`; one `"stdout"` event, result `Vint n` with
`n = out.length`, memory unchanged.

* `printfFam_props : FamPropsDet printfFam`;
* `fmtExec` (executable `Fmt`, `fmtExec_sound` / `fmtExec_complete`) and
  `printfExec` with `printfExec_sound` / `printfExec_complete`;
* `fmtClasses`: the argument types a format consumes (used by `safec-lint`);
* `printf_nonvacuous` and `printf_stuck`, `badFormats_rejected`: in the module
  `LibcPrintfWitness` (same names), which this module does not import, so that
  the kernel-checked witnesses stay off the import path of every libc user.
-/

namespace SafeCompCert
namespace LibcPrintf

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcOutput

/-! ## The accepted signatures -/

/-- The argument types accepted after the format. -/
def argOk : XType → Bool
  | .Xint | .Xlong | .Xptr => true
  | _ => false

/-- The calling convention of a call to `printf`: one fixed argument. -/
def printfCc : CallingConvention := ⟨some 1, false, false⟩

/-- The signatures given to the `printf` semantics. -/
def printfAccepts (sg : Signature) : Bool :=
  match sg.sigArgs with
  | .Xptr :: rest => rest.all argOk && sg.sigRes == .Xint && sg.sigCc == printfCc
  | _ => false

theorem printfAccepts_res {sg : Signature} (h : printfAccepts sg = true) :
    sg.sigRes = .Xint := by
  unfold printfAccepts at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  · cases h

/-! ## Conversion specifications and the scanner -/

/-- The conversions. -/
inductive Conv where
  | d | i | u | x | X | o | c | s
  deriving DecidableEq, Repr

/-- The length modifiers (`none` = no modifier). -/
inductive LenMod where
  | none | hh | h | l | ll | z | j | t
  deriving DecidableEq, Repr

/-- The width: a fixed number (`fixed 0` when absent) or `*`. -/
inductive Width where
  | fixed (n : Nat)
  | star
  deriving DecidableEq, Repr

/-- A conversion specification. -/
structure Spec where
  minus : Bool
  zero : Bool
  width : Width
  len : LenMod
  conv : Conv
  deriving DecidableEq, Repr

/-- A format token: a literal byte (`%%` is the literal `%`) or a conversion
specification. -/
inductive Tok where
  | lit (c : Byte)
  | conv (sp : Spec)
  deriving DecidableEq, Repr

/-- `0 … 9`. -/
def isDigit (c : Byte) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- The flags `-` and `0`, in any number and order. -/
def scanFlags : List Byte → Bool → Bool → Bool × Bool × List Byte
  | c :: tl, mi, z =>
      if c = 45 then scanFlags tl true z
      else if c = 48 then scanFlags tl mi true
      else (mi, z, c :: tl)
  | [], mi, z => (mi, z, [])

/-- Decimal digits, accumulated in `n`. -/
def scanDigits : List Byte → Nat → Nat × List Byte
  | c :: tl, n => if isDigit c then scanDigits tl (10 * n + (c.toNat - 48)) else (n, c :: tl)
  | [], n => (n, [])

/-- The width (after the flags, so a digit here is not `0`). -/
def scanWidth : List Byte → Option (Width × List Byte)
  | c :: tl =>
      if c = 42 then some (.star, tl)
      else if isDigit c then
        match scanDigits (c :: tl) 0 with
        | (n, r) => if n ≤ intMax then some (.fixed n, r) else none
      else some (.fixed 0, c :: tl)
  | [] => some (.fixed 0, [])

/-- The length modifier. -/
def scanLen : List Byte → LenMod × List Byte
  | c :: tl =>
      if c = 104 then
        match tl with
        | d :: tl' => if d = 104 then (.hh, tl') else (.h, tl)
        | [] => (.h, tl)
      else if c = 108 then
        match tl with
        | d :: tl' => if d = 108 then (.ll, tl') else (.l, tl)
        | [] => (.l, tl)
      else if c = 122 then (.z, tl)
      else if c = 106 then (.j, tl)
      else if c = 116 then (.t, tl)
      else (.none, c :: tl)
  | [] => (.none, [])

/-- The conversion byte. -/
def convOf (c : Byte) : Option Conv :=
  if c = 100 then some .d else if c = 105 then some .i else if c = 117 then some .u
  else if c = 120 then some .x else if c = 88 then some .X else if c = 111 then some .o
  else if c = 99 then some .c else if c = 115 then some .s else none

/-- One conversion specification, after its `%` (not `%%`). -/
def scanSpec (r : List Byte) : Option (Spec × List Byte) :=
  match scanFlags r false false with
  | (mi, z, r) =>
    match scanWidth r with
    | none => none
    | some (w, r) =>
      match scanLen r with
      | (len, r) =>
        match r with
        | [] => none
        | c :: r =>
          match convOf c with
          | none => none
          | some cv =>
              if (cv = .c ∨ cv = .s) ∧ (z = true ∨ len ≠ .none) then none
              else some (⟨mi, z, w, len, cv⟩, r)

/-- The scanner, with fuel (every step consumes at least one byte). -/
def scan : Nat → List Byte → Option (List Tok)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, c :: tl =>
      if c = 37 then
        match tl with
        | [] => none
        | d :: tl' =>
            if d = 37 then (scan fuel tl').map (.lit 37 :: ·)
            else
              match scanSpec tl with
              | some (sp, r) => (scan fuel r).map (.conv sp :: ·)
              | none => none
      else (scan fuel tl).map (.lit c :: ·)

/-- The tokens of a format (`none`: an unsupported or malformed
specification). -/
def scanFmt (cs : List Byte) : Option (List Tok) := scan (cs.length + 1) cs

/-! ## Rendering one conversion -/

/-- The modifiers that select a 64-bit argument. -/
def isLong : LenMod → Bool
  | .l | .ll | .z | .j | .t => true
  | _ => false

/-- The digits of `n` in `base`, as ASCII bytes (`upper`: `A-F`). -/
def digits (base : Nat) (upper : Bool) (n : Nat) : List Byte :=
  (Nat.toDigits base n).map (fun ch =>
    BitVec.ofNat 8 (if upper && decide (97 ≤ ch.toNat) then ch.toNat - 32 else ch.toNat))

/-- The sign and the digits of a numeric conversion, given the signed (`z`)
and unsigned (`n`) readings of the argument. -/
def numBody : Conv → Int → Nat → Option (List Byte × List Byte)
  | .d, z, _ | .i, z, _ => some (if z < 0 then [45] else [], digits 10 false z.natAbs)
  | .u, _, n => some ([], digits 10 false n)
  | .x, _, n => some ([], digits 16 false n)
  | .X, _, n => some ([], digits 16 true n)
  | .o, _, n => some ([], digits 8 false n)
  | .c, _, _ | .s, _, _ => none

/-- The sign and the digits (or the character) of a non-string
conversion. -/
def body (sp : Spec) : Val → Option (List Byte × List Byte)
  | .Vint n =>
      match sp.len with
      | .none =>
          if sp.conv = .c then some ([], [Wrd.repr 8 (Wrd.unsigned n)])
          else numBody sp.conv (Wrd.signed n) (Wrd.unsigned n).toNat
      | .hh =>
          numBody sp.conv (Wrd.signed (Wrd.repr 8 (Wrd.unsigned n)))
            (Wrd.unsigned (Wrd.repr 8 (Wrd.unsigned n))).toNat
      | .h =>
          numBody sp.conv (Wrd.signed (Wrd.repr 16 (Wrd.unsigned n)))
            (Wrd.unsigned (Wrd.repr 16 (Wrd.unsigned n))).toNat
      | _ => none
  | .Vlong n =>
      if isLong sp.len then numBody sp.conv (Wrd.signed n) (Wrd.unsigned n).toNat else none
  | _ => none

/-- Padding to width `w`: on the right with spaces (`minus`), with zeros
between the sign and the digits (`zero`), or on the left with spaces. -/
def pad (minus zero : Bool) (w : Nat) (sign ds : List Byte) : List Byte :=
  if minus then sign ++ ds ++ List.replicate (w - (sign.length + ds.length)) 32
  else if zero then sign ++ List.replicate (w - (sign.length + ds.length)) 48 ++ ds
  else List.replicate (w - (sign.length + ds.length)) 32 ++ sign ++ ds

/-- A non-string conversion with the effective `-` flag and width. -/
def render (sp : Spec) (minus : Bool) (w : Nat) (v : Val) : Option (List Byte) :=
  (body sp v).map fun p => pad minus sp.zero w p.1 p.2

theorem body_val {sp : Spec} {v : Val} {r : List Byte × List Byte} (h : body sp v = some r) :
    (∃ n, v = .Vint n) ∨ (∃ n, v = .Vlong n) := by
  cases v with
  | Vint n => exact .inl ⟨n, rfl⟩
  | Vlong n => exact .inr ⟨n, rfl⟩
  | _ => simp [body] at h

theorem render_val {sp : Spec} {mi : Bool} {w : Nat} {v : Val} {p : List Byte}
    (h : render sp mi w v = some p) : (∃ n, v = .Vint n) ∨ (∃ n, v = .Vlong n) := by
  unfold render at h
  cases hb : body sp v with
  | none => rw [hb] at h; cases h
  | some r => exact body_val hb

/-! ## The formatter as a relation -/

/-- One converted argument `v` with the effective `-` flag `mi` and width
`w` writes `p`. -/
inductive Piece (m : Mem) (sp : Spec) (mi : Bool) (w : Nat) : Val → List Byte → Prop where
  | pure (v : Val) (p : List Byte) :
      sp.conv ≠ .s → render sp mi w v = some p → Piece m sp mi w v p
  | str (b : Block) (ofs : Ptrofs) (cs : List Byte) :
      sp.conv = .s → CStr m b (Ptrofs.unsigned ofs) cs →
      Piece m sp mi w (.Vptr b ofs) (pad mi false w [] cs)

/-- `Fmt m toks args out`: the tokens `toks`, run against the arguments
`args` in memory `m`, write `out`. -/
inductive Fmt (m : Mem) : List Tok → List Val → List Byte → Prop where
  | nil (args : List Val) : Fmt m [] args []
  | lit (c : Byte) (toks : List Tok) (args : List Val) (out : List Byte) :
      Fmt m toks args out → Fmt m (.lit c :: toks) args (c :: out)
  | fixed (sp : Spec) (n : Nat) (v : Val) (toks : List Tok) (args : List Val)
      (p out : List Byte) :
      sp.width = .fixed n → Piece m sp sp.minus n v p → Fmt m toks args out →
      Fmt m (.conv sp :: toks) (v :: args) (p ++ out)
  | star (sp : Spec) (k : Wrd 32) (v : Val) (toks : List Tok) (args : List Val)
      (p out : List Byte) :
      sp.width = .star → (Wrd.signed k).natAbs ≤ intMax →
      Piece m sp (sp.minus || decide (Wrd.signed k < 0)) (Wrd.signed k).natAbs v p →
      Fmt m toks args out →
      Fmt m (.conv sp :: toks) (.Vint k :: v :: args) (p ++ out)

theorem piece_det {m : Mem} {sp : Spec} {mi : Bool} {w : Nat} {v : Val} {p p' : List Byte}
    (h : Piece m sp mi w v p) (h' : Piece m sp mi w v p') : p = p' := by
  cases h with
  | pure _ _ hs hr =>
      cases h' with
      | pure _ _ _ hr' => rw [hr] at hr'; cases hr'; rfl
      | str _ _ _ hs' _ => exact absurd hs' hs
  | str b ofs cs hs hc =>
      cases h' with
      | pure _ _ hs' _ => exact absurd hs hs'
      | str _ _ cs' _ hc' => rw [cstr_unique hc hc']

theorem fmt_det {m : Mem} {toks : List Tok} {args : List Val} {out out' : List Byte}
    (h : Fmt m toks args out) (h' : Fmt m toks args out') : out = out' := by
  induction h generalizing out' with
  | nil => cases h'; rfl
  | lit c toks args out _ ih => cases h' with | lit _ _ _ out' h' => rw [ih h']
  | fixed sp n v toks args p out hw hp _ ih =>
      cases h' with
      | fixed _ n' _ _ _ p' out' hw' hp' h' =>
          rw [hw] at hw'; cases hw'
          rw [piece_det hp hp', ih h']
      | star _ _ _ _ _ _ _ hw' => rw [hw] at hw'; cases hw'
  | star sp k v toks args p out hw _ hp _ ih =>
      cases h' with
      | fixed _ _ _ _ _ _ _ hw' => rw [hw] at hw'; cases hw'
      | star _ _ _ _ _ p' out' _ _ hp' h' => rw [piece_det hp hp', ih h']

/-- `Piece` is transported along a value relation that maps integers to
themselves and strings to strings. -/
theorem piece_transport {m m' : Mem} {Rv : Val → Val → Prop}
    (hint : ∀ n v', Rv (.Vint n) v' → v' = .Vint n)
    (hlong : ∀ n v', Rv (.Vlong n) v' → v' = .Vlong n)
    (hstr : ∀ b ofs v' cs, Rv (.Vptr b ofs) v' → CStr m b (Ptrofs.unsigned ofs) cs →
      ∃ b' ofs', v' = .Vptr b' ofs' ∧ CStr m' b' (Ptrofs.unsigned ofs') cs)
    {sp : Spec} {mi : Bool} {w : Nat} {v v' : Val} {p : List Byte}
    (h : Piece m sp mi w v p) (hv : Rv v v') : Piece m' sp mi w v' p := by
  cases h with
  | pure _ _ hs hr =>
      rcases render_val hr with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [hint n v' hv]; exact .pure _ _ hs hr
      · rw [hlong n v' hv]; exact .pure _ _ hs hr
  | str b ofs cs hs hc =>
      obtain ⟨b', ofs', rfl, hc'⟩ := hstr b ofs v' cs hv hc
      exact .str b' ofs' cs hs hc'

/-- `Fmt` is transported along a list relation built from such a value
relation. -/
theorem fmt_transport {m m' : Mem} {Rv : Val → Val → Prop} (Rl : List Val → List Val → Prop)
    (hcons : ∀ v as as', Rl (v :: as) as' → ∃ v' as'', as' = v' :: as'' ∧ Rv v v' ∧ Rl as as'')
    (hint : ∀ n v', Rv (.Vint n) v' → v' = .Vint n)
    (hlong : ∀ n v', Rv (.Vlong n) v' → v' = .Vlong n)
    (hstr : ∀ b ofs v' cs, Rv (.Vptr b ofs) v' → CStr m b (Ptrofs.unsigned ofs) cs →
      ∃ b' ofs', v' = .Vptr b' ofs' ∧ CStr m' b' (Ptrofs.unsigned ofs') cs)
    {toks : List Tok} {args : List Val} {out : List Byte} (h : Fmt m toks args out) :
    ∀ args', Rl args args' → Fmt m' toks args' out := by
  induction h with
  | nil => intro _ _; exact .nil _
  | lit c toks args out _ ih => intro args' hr; exact .lit c toks args' out (ih args' hr)
  | fixed sp n v toks args p out hw hp _ ih =>
      intro args' hr
      obtain ⟨v', as'', rfl, hv, hr'⟩ := hcons v args args' hr
      exact .fixed sp n v' toks as'' p out hw (piece_transport hint hlong hstr hp hv) (ih as'' hr')
  | star sp k v toks args p out hw hk hp _ ih =>
      intro args' hr
      obtain ⟨k', as₁, rfl, hkv, hr₁⟩ := hcons _ _ args' hr
      obtain rfl := hint k k' hkv
      obtain ⟨v', as'', rfl, hv, hr'⟩ := hcons v args as₁ hr₁
      exact .star sp k v' toks as'' p out hw hk (piece_transport hint hlong hstr hp hv)
        (ih as'' hr')

/-! ## The semantics -/

/-- What `printf` writes. -/
inductive PrintfOut : List Val → Mem → List Byte → Prop where
  | intro (b : Block) (ofs : Ptrofs) (rest : List Val) (m : Mem) (cs : List Byte)
      (toks : List Tok) (out : List Byte) :
      CStr m b (Ptrofs.unsigned ofs) cs → scanFmt cs = some toks → Fmt m toks rest out →
      PrintfOut (.Vptr b ofs :: rest) m out

/-- The relational specification of `printf`. -/
abbrev PrintfSem : ExtcallSem := OutputSem byteCount PrintfOut

/-- The family entry: `printf` at every accepted signature. -/
def printfFam : FamSpec := ⟨"printf", printfAccepts, fun _ => PrintfSem⟩

theorem printf_outProps : OutProps PrintfOut where
  det := by
    intro _ _ _ _ h h'
    cases h with
    | intro b ofs rest m cs toks out hs hsc hf =>
    cases h' with
    | intro _ _ _ _ cs' toks' out' hs' hsc' hf' =>
    rw [cstr_unique hs hs', hsc'] at hsc
    cases hsc
    exact fmt_det hf hf'
  inject := by
    intro f vargs m m' vargs' bs hm hwf hargs h
    cases h with
    | intro b ofs rest m cs toks out hs hsc hf =>
    cases hargs with
    | cons hv hrest =>
    cases hv with
    | ptr _ _ b' ofs' δ hmap hofs =>
    refine .intro b' ofs' _ m' cs toks bs (cstr_inject hm hwf (.ptr _ _ _ _ δ hmap hofs) hs) hsc ?_
    refine fmt_transport (Rv := Val.Inject f) (Val.InjectList f) ?_ ?_ ?_ ?_ hf _ hrest
    · intro v as as' hr
      cases hr with
      | cons hv hr' => exact ⟨_, _, rfl, hv, hr'⟩
    · intro n v' hv; cases hv; rfl
    · intro n v' hv; cases hv; rfl
    · intro b ofs v' cs hv hc
      cases hv with
      | ptr _ _ b' ofs' δ hmap hofs =>
          exact ⟨b', ofs', rfl, cstr_inject hm hwf (.ptr _ _ _ _ δ hmap hofs) hc⟩
  memExtends := by
    intro vargs m m' vargs' bs hext hargs h
    cases h with
    | intro b ofs rest m cs toks out hs hsc hf =>
    cases hargs with
    | cons hv hrest =>
    cases hv
    refine .intro b ofs _ m' cs toks bs (cstr_extends hext hs) hsc ?_
    refine fmt_transport (Rv := Val.Lessdef) Val.LessdefList ?_ ?_ ?_ ?_ hf _ hrest
    · intro v as as' hr
      cases hr with
      | cons hv hr' => exact ⟨_, _, rfl, hv, hr'⟩
    · intro n v' hv; cases hv; rfl
    · intro n v' hv; cases hv; rfl
    · intro b ofs v' cs hv hc
      cases hv
      exact ⟨b, ofs, rfl, cstr_extends hext hc⟩

theorem printfFam_props : FamPropsDet printfFam :=
  fun _ hacc => outputSem_props printf_outProps (printfAccepts_res hacc)

/-! ## Executable version -/

/-- The executable `Piece` (strings read with at most `fuel` bytes). -/
def pieceExec (fuel : Nat) (m : Mem) (sp : Spec) (mi : Bool) (w : Nat) (v : Val) :
    Option (List Byte) :=
  if sp.conv = .s then
    match v with
    | .Vptr b ofs => (readStr m b fuel (Ptrofs.unsigned ofs)).map (pad mi false w [])
    | _ => none
  else render sp mi w v

/-- The executable `Fmt`. -/
def fmtExec (fuel : Nat) (m : Mem) : List Tok → List Val → Option (List Byte)
  | [], _ => some []
  | .lit c :: toks, args => (fmtExec fuel m toks args).map (c :: ·)
  | .conv sp :: toks, args =>
      match sp.width, args with
      | .fixed n, v :: args =>
          (pieceExec fuel m sp sp.minus n v).bind fun p =>
            (fmtExec fuel m toks args).map (p ++ ·)
      | .star, .Vint k :: v :: args =>
          if (Wrd.signed k).natAbs ≤ intMax then
            (pieceExec fuel m sp (sp.minus || decide (Wrd.signed k < 0))
              (Wrd.signed k).natAbs v).bind fun p => (fmtExec fuel m toks args).map (p ++ ·)
          else none
      | _, _ => none

theorem pieceExec_sound {fuel : Nat} {m : Mem} {sp : Spec} {mi : Bool} {w : Nat} {v : Val}
    {p : List Byte} (h : pieceExec fuel m sp mi w v = some p) : Piece m sp mi w v p := by
  unfold pieceExec at h
  split at h
  · rename_i hs
    split at h
    · rename_i b ofs
      cases hr : readStr m b fuel (Ptrofs.unsigned ofs) with
      | none => rw [hr] at h; cases h
      | some cs =>
          rw [hr] at h; cases h
          exact .str b ofs cs hs ((readStr_iff _ _ _ _ _).mp hr).1
    · cases h
  · rename_i hs
    exact .pure v p hs h

theorem pieceExec_complete {m : Mem} {sp : Spec} {mi : Bool} {w : Nat} {v : Val}
    {p : List Byte} (h : Piece m sp mi w v p) :
    ∃ N : Nat, ∀ fuel, N < fuel → pieceExec fuel m sp mi w v = some p := by
  cases h with
  | pure _ _ hs hr => exact ⟨0, fun _ _ => by simp only [pieceExec, if_neg hs, hr]⟩
  | str b ofs cs hs hc =>
      refine ⟨cs.length, fun fuel hlt => ?_⟩
      simp only [pieceExec, if_pos hs, (readStr_iff _ _ _ _ _).mpr ⟨hc, hlt⟩, Option.map_some]

theorem fmtExec_sound {fuel : Nat} {m : Mem} :
    ∀ (toks : List Tok) (args : List Val) (out : List Byte),
      fmtExec fuel m toks args = some out → Fmt m toks args out := by
  intro toks
  induction toks with
  | nil => intro args out h; cases h; exact .nil _
  | cons tk toks ih =>
      intro args out h
      cases tk with
      | lit c =>
          simp only [fmtExec] at h
          cases hr : fmtExec fuel m toks args with
          | none => rw [hr] at h; cases h
          | some o => rw [hr] at h; cases h; exact .lit c toks args o (ih args o hr)
      | conv sp =>
          simp only [fmtExec] at h
          split at h
          · rename_i n v args' hw
            cases hp : pieceExec fuel m sp sp.minus n v with
            | none => rw [hp] at h; cases h
            | some p =>
                rw [hp] at h
                cases hr : fmtExec fuel m toks args' with
                | none => simp only [hr, Option.bind_some, Option.map_none] at h; cases h
                | some o =>
                    simp only [hr, Option.bind_some, Option.map_some] at h; cases h
                    exact .fixed sp n v toks args' p o hw (pieceExec_sound hp) (ih args' o hr)
          · rename_i k v args' hw
            split at h
            · rename_i hk
              cases hp : pieceExec fuel m sp (sp.minus || decide (Wrd.signed k < 0))
                  (Wrd.signed k).natAbs v with
              | none => rw [hp] at h; cases h
              | some p =>
                  rw [hp] at h
                  cases hr : fmtExec fuel m toks args' with
                  | none => simp only [hr, Option.bind_some, Option.map_none] at h; cases h
                  | some o =>
                      simp only [hr, Option.bind_some, Option.map_some] at h; cases h
                      exact .star sp k v toks args' p o hw hk (pieceExec_sound hp)
                        (ih args' o hr)
            · cases h
          · cases h

theorem fmtExec_complete {m : Mem} {toks : List Tok} {args : List Val} {out : List Byte}
    (h : Fmt m toks args out) :
    ∃ N : Nat, ∀ fuel, N < fuel → fmtExec fuel m toks args = some out := by
  induction h with
  | nil => exact ⟨0, fun _ _ => by simp only [fmtExec]⟩
  | lit c toks args out _ ih =>
      obtain ⟨N, hN⟩ := ih
      exact ⟨N, fun fuel hf => by simp only [fmtExec, hN fuel hf, Option.map_some]⟩
  | fixed sp n v toks args p out hw hp _ ih =>
      obtain ⟨N₁, h₁⟩ := pieceExec_complete hp
      obtain ⟨N₂, h₂⟩ := ih
      refine ⟨max N₁ N₂, fun fuel hf => ?_⟩
      simp only [fmtExec, hw, h₁ fuel (by omega), h₂ fuel (by omega), Option.bind_some,
        Option.map_some]
  | star sp k v toks args p out hw hk hp _ ih =>
      obtain ⟨N₁, h₁⟩ := pieceExec_complete hp
      obtain ⟨N₂, h₂⟩ := ih
      refine ⟨max N₁ N₂, fun fuel hf => ?_⟩
      simp only [fmtExec, hw, if_pos hk, h₁ fuel (by omega), h₂ fuel (by omega),
        Option.bind_some, Option.map_some]

/-- The executable output relation of `printf`. -/
def printfOut (fuel : Nat) (vargs : List Val) (m : Mem) : Option (List Byte) :=
  match vargs with
  | .Vptr b ofs :: rest =>
      (readStr m b fuel (Ptrofs.unsigned ofs)).bind fun cs =>
        (scanFmt cs).bind fun toks => fmtExec fuel m toks rest
  | _ => none

/-- The executable `printf`. -/
def printfExec : Nat → List Val → Mem → Option (Trace × Val × Mem) :=
  outputExec byteCount printfOut

theorem printfOut_sound {fuel : Nat} {vargs : List Val} {m : Mem} {bs : List Byte}
    (h : printfOut fuel vargs m = some bs) : PrintfOut vargs m bs := by
  unfold printfOut at h
  split at h
  · rename_i b ofs rest
    cases hr : readStr m b fuel (Ptrofs.unsigned ofs) with
    | none => rw [hr] at h; cases h
    | some cs =>
        rw [hr] at h
        cases hs : scanFmt cs with
        | none => simp only [Option.bind_some, hs, Option.bind_none] at h; cases h
        | some toks =>
            simp only [Option.bind_some, hs] at h
            exact .intro b ofs rest m cs toks bs ((readStr_iff _ _ _ _ _).mp hr).1 hs
              (fmtExec_sound _ _ _ h)
  · cases h

theorem printfOut_complete {vargs : List Val} {m : Mem} {bs : List Byte}
    (h : PrintfOut vargs m bs) :
    ∃ N : Nat, ∀ fuel, N < fuel → printfOut fuel vargs m = some bs := by
  cases h with
  | intro b ofs rest m cs toks out hs hsc hf =>
      obtain ⟨N, hN⟩ := fmtExec_complete hf
      refine ⟨max cs.length N, fun fuel hlt => ?_⟩
      have hr : readStr m b fuel (Ptrofs.unsigned ofs) = some cs :=
        (readStr_iff m b fuel _ cs).mpr ⟨hs, by omega⟩
      simp only [printfOut, hr, Option.bind_some, hsc, hN fuel (by omega)]

theorem printfExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : printfExec fuel vargs m = some (t, v, m')) (ge : Senv) :
    PrintfSem ge vargs m t v m' :=
  outputExec_sound (Out := PrintfOut) (fun _ _ _ _ h => printfOut_sound h) h ge

theorem printfExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : PrintfSem ge vargs m t v m') :
    ∃ N : Nat, ∀ fuel, N < fuel → printfExec fuel vargs m = some (t, v, m') :=
  outputExec_complete (Out := PrintfOut) (fun _ _ _ h => printfOut_complete h) h

/-! ## Argument classes (for `safec-lint`) -/

/-- The argument type a conversion consumes. -/
def convClass (sp : Spec) : XType :=
  match sp.conv with
  | .c => .Xint
  | .s => .Xptr
  | _ => if isLong sp.len then .Xlong else .Xint

/-- The argument types a token consumes (a `*` width first). -/
def tokClasses : Tok → List XType
  | .lit _ => []
  | .conv sp =>
      match sp.width with
      | .star => [.Xint, convClass sp]
      | .fixed _ => [convClass sp]

/-- The argument types a format consumes, in order (`none`: the format is
outside the supported subset). -/
def fmtClasses (cs : List Byte) : Option (List XType) :=
  (scanFmt cs).map (List.flatMap tokClasses)

/-! ## Inversion and stuck lemmas -/

theorem printfSem_inv {ge : Senv} {b : Block} {ofs : Ptrofs} {rest : List Val} {m : Mem}
    {t : Trace} {v : Val} {m' : Mem} (h : PrintfSem ge (.Vptr b ofs :: rest) m t v m') :
    ∃ cs toks out, CStr m b (Ptrofs.unsigned ofs) cs ∧ scanFmt cs = some toks ∧
      Fmt m toks rest out ∧ t = [outEvent out] ∧ v = .Vint (Wrd.repr 32 out.length) ∧
      m' = m := by
  cases h with
  | intro bs hout _ =>
  cases hout with
  | intro _ _ _ _ cs toks _ hs hsc hf => exact ⟨cs, toks, bs, hs, hsc, hf, rfl, rfl, rfl⟩

/-- A format outside the supported subset is stuck. -/
theorem printf_stuck_scan {ge : Senv} {b : Block} {ofs : Ptrofs} {rest : List Val} {m : Mem}
    {fuel : Nat} {cs : List Byte} (hr : readStr m b fuel (Ptrofs.unsigned ofs) = some cs)
    (hsc : scanFmt cs = none) (t : Trace) (v : Val) (m' : Mem) :
    ¬ PrintfSem ge (.Vptr b ofs :: rest) m t v m' := by
  intro h
  obtain ⟨cs', toks, _, hs, hsc', _⟩ := printfSem_inv h
  rw [cstr_unique hs ((readStr_iff _ _ _ _ _).mp hr).1, hsc] at hsc'
  cases hsc'

/-- No `%s` among the tokens. -/
def noStr (toks : List Tok) : Bool :=
  toks.all fun | .conv sp => decide (sp.conv ≠ .s) | .lit _ => true

/-- Without `%s` the executable formatter does not depend on its fuel. -/
theorem fmtExec_noStr {m : Mem} {toks : List Tok} {args : List Val} {out : List Byte}
    (h : Fmt m toks args out) (hn : noStr toks = true) (fuel : Nat) :
    fmtExec fuel m toks args = some out := by
  induction h with
  | nil => rfl
  | lit c toks args out _ ih =>
      simp only [noStr, List.all_cons, Bool.true_and] at hn
      simp only [fmtExec, ih hn, Option.map_some]
  | fixed sp n v toks args p out hw hp _ ih =>
      simp only [noStr, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hn
      cases hp with
      | pure _ _ hs hr =>
          simp only [fmtExec, hw, pieceExec, if_neg hs, hr, Option.bind_some, ih hn.2,
            Option.map_some]
      | str _ _ _ hs _ => exact absurd hs hn.1
  | star sp k v toks args p out hw hk hp _ ih =>
      simp only [noStr, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hn
      cases hp with
      | pure _ _ hs hr =>
          simp only [fmtExec, hw, if_pos hk, pieceExec, if_neg hs, hr, Option.bind_some,
            ih hn.2, Option.map_some]
      | str _ _ _ hs _ => exact absurd hs hn.1

/-- A format without `%s` whose executable run fails is stuck (format/argument
mismatch, missing argument). -/
theorem printf_stuck_noStr {ge : Senv} {b : Block} {ofs : Ptrofs} {rest : List Val}
    {m : Mem} {fuel : Nat} {cs : List Byte} (toks : List Tok)
    (hr : readStr m b fuel (Ptrofs.unsigned ofs) = some cs) (hsc : scanFmt cs = some toks)
    (hn : noStr toks = true) (hnone : fmtExec 0 m toks rest = none)
    (t : Trace) (v : Val) (m' : Mem) : ¬ PrintfSem ge (.Vptr b ofs :: rest) m t v m' := by
  intro h
  obtain ⟨cs', toks', out, hs, hsc', hf, _⟩ := printfSem_inv h
  rw [cstr_unique hs ((readStr_iff _ _ _ _ _).mp hr).1, hsc] at hsc'
  cases hsc'
  rw [fmtExec_noStr hf hn 0] at hnone
  cases hnone

/-- No string at `o` in block `b` if the byte at `o + j` is unreadable and
the reader fails within `j + 1` bytes. -/
theorem cstr_absent {m : Mem} {b : Block} {o : Int} {j : Nat} {cs : List Byte}
    (hj : (Mem.loadbytes m b (o + j) 1).isNone = true) (hr : readStr m b (j + 1) o = none) :
    ¬ CStr m b o cs := by
  intro h
  by_cases hlt : j < cs.length
  · rw [(h.1 j hlt).2] at hj; cases hj
  · by_cases heq : j = cs.length
    · subst heq; rw [h.2] at hj; cases hj
    · rw [(readStr_iff _ _ _ _ _).mpr ⟨h, by omega⟩] at hr; cases hr

end LibcPrintf
end SafeCompCert
