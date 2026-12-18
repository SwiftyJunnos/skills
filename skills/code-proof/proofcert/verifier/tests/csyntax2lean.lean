/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import CompCert.Driver.Load
import Std.Data.HashMap

/-!
# Csyntax export → Lean source

`lake env lean --run tests/csyntax2lean.lean <file.sexp> <Namespace> [Import]`

Prints, on standard output, a Lean module defining the CompCert C program of
a `tools/csyntax2sexp` export as Lean terms, so that kernel proofs can be
stated about it (`Testing.BigstepToy`, `Testing.BigstepJsmn`):

* `types`, `defs`, `pub`, `mainId`, `firstUnused`: the arguments of
  `makeProgram` and the exporter's first unused identifier, exactly what
  `Load.decProgram` builds (the program itself is `makeProgram types defs pub
  mainId`, stated in the importing file);
* one definition per function (`fn_<name>`) and one per distinct C type
  (`T<n>`), to keep the terms small.

The translation mirrors the decoders of `CompCert/Driver/Load.lean` case by
case (same tags, same constructors); it is an unverified convenience.  The
generated term can be cross-checked against the loader by evaluating both
(`Load.loadString` on the `.sexp`).
-/

open CompCert CompCert.Sexp

abbrev G := StateT (Std.HashMap String String × Array String) (Except String)

def lift {α : Type} (x : Except String α) : G α := StateT.lift x

def paren (s : String) : String := s!"({s})"

def intLit (n : Int) : String := if n < 0 then s!"({n})" else s!"{n}"

def listLit (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

/-! Long lines.  The `.ilean` file that Lake asks Lean for with every module records the position of every
identifier, and Lean computes each position by scanning its line from the start: the cost is quadratic in the
length of a line (about 10 s, a third of the build of a zlib program, for initialisation tables printed on lines of
up to 117,000 characters).  So the long list literals (initialisers of global variables, `types`, `pub`, the members
of a composite) are printed over several lines.  Line breaks are whitespace: the elaborated terms are the same.
They are put only inside `[ … ]`, where the parser checks no column, and where nothing that checks columns (a field
of a structure instance) follows on the same line. -/

/-- A list literal longer than this (in bytes) is printed over several lines. -/
def wrapWidth : Nat := 160

/-- The width (in bytes) to which the elements of a wrapped list literal are filled. -/
def fillWidth : Nat := 100

/-- `listLit l` if it fits in `wrapWidth`; otherwise the elements filled into lines of about `fillWidth` bytes,
each line after the first indented by `ind` spaces. -/
def listLitFill (ind : Nat) (l : List String) : String := Id.run do
  let one := listLit l
  if one.utf8ByteSize ≤ wrapWidth then return one
  let pad := "".pushn ' ' ind
  let mut lines : Array String := #[]
  let mut cur := ""
  for x in l do
    if cur.isEmpty then
      cur := x
    else if cur.utf8ByteSize + 2 + x.utf8ByteSize > fillWidth then
      lines := lines.push (cur ++ ",")
      cur := pad ++ x
    else
      cur := cur ++ ", " ++ x
  lines := lines.push cur
  return "[" ++ "\n".intercalate lines.toList ++ "]"

/-- `listLit l` if it fits in `wrapWidth`; otherwise one element per line, indented by `ind` spaces. -/
def listLitLines (ind : Nat) (l : List String) : String :=
  let one := listLit l
  if one.utf8ByteSize ≤ wrapWidth then one
  else
    let pad := "".pushn ' ' ind
    "[\n" ++ pad ++ (",\n" ++ pad).intercalate l ++ "]"

def optLit (o : Option String) : String :=
  match o with
  | none => "none"
  | some s => s!"(some {s})"

def boolLit (b : Bool) : String := if b then "true" else "false"

def strLit (s : String) : String := s.quote

def gPos (e : Sexp) : G String := do
  let n ← lift (toNat e)
  if n ≥ 1 then return s!"{n}" else throw "non-positive identifier"

def gIntsize (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "I8" => return "Intsize.I8" | "I16" => return "Intsize.I16"
  | "I32" => return "Intsize.I32" | "IBool" => return "Intsize.IBool"
  | a => throw s!"unknown intsize '{a}'"

def gSignedness (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "signed" => return "Signedness.Signed" | "unsigned" => return "Signedness.Unsigned"
  | a => throw s!"unknown signedness '{a}'"

def gFloatsize (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "F32" => return "Floatsize.F32" | "F64" => return "Floatsize.F64"
  | a => throw s!"unknown floatsize '{a}'"

def gOption (f : Sexp → G String) (e : Sexp) : G String := do
  match e with
  | .atom "none" => return "none"
  | _ => do let a ← lift (tagged "some" e); return s!"(some {← f (← lift (nth a 0))})"

def gNat (e : Sexp) : G String := do return s!"{← lift (toNat e)}"
def gInt (e : Sexp) : G String := do return intLit (← lift (toInt e))
def gBool (e : Sexp) : G String := do return boolLit (← lift (toBool e))

def gList (f : Sexp → G String) (e : Sexp) : G String := do
  let l ← lift (expectNode e)
  let mut out := #[]
  for x in l do out := out.push (← f x)
  return listLit out.toList

/-- `gList`, printed with `lit` (`listLitFill`, `listLitLines`). -/
def gListWith (lit : List String → String) (f : Sexp → G String) (e : Sexp) : G String := do
  let l ← lift (expectNode e)
  let mut out := #[]
  for x in l do out := out.push (← f x)
  return lit out.toList

def gAttr (e : Sexp) : G String := do
  let a ← lift (tagged "attr" e)
  let vol ← lift (toBool (← lift (nth a 0)))
  let al ← gOption gNat (← lift (nth a 1))
  if !vol && al == "none" then return "noattr"
  return s!"(\{ attrVolatile := {boolLit vol}, attrAlignas := {al} } : Attr)"

def gCallconv (e : Sexp) : G String := do
  let a ← lift (tagged "cc" e)
  let va ← gOption gInt (← lift (nth a 0))
  let un ← gBool (← lift (nth a 1))
  let sr ← gBool (← lift (nth a 2))
  if va == "none" && un == "false" && sr == "false" then return "ccDefault"
  return s!"(\{ ccVararg := {va}, ccUnproto := {un}, ccStructret := {sr} } : CallingConvention)"

def gTyp (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "tint" => return "Typ.Tint" | "tfloat" => return "Typ.Tfloat"
  | "tlong" => return "Typ.Tlong" | "tsingle" => return "Typ.Tsingle"
  | "tany32" => return "Typ.Tany32" | "tany64" => return "Typ.Tany64"
  | a => throw s!"unknown typ '{a}'"

def gXType (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "xbool" => return "XType.Xbool"
  | "xint8s" => return "XType.Xint8signed" | "xint8u" => return "XType.Xint8unsigned"
  | "xint16s" => return "XType.Xint16signed" | "xint16u" => return "XType.Xint16unsigned"
  | "xint" => return "XType.Xint" | "xfloat" => return "XType.Xfloat"
  | "xlong" => return "XType.Xlong" | "xsingle" => return "XType.Xsingle"
  | "xptr" => return "XType.Xptr" | "xany32" => return "XType.Xany32"
  | "xany64" => return "XType.Xany64" | "xvoid" => return "XType.Xvoid"
  | a => throw s!"unknown xtype '{a}'"

def gChunk (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "mbool" => return "MemoryChunk.Mbool"
  | "mint8s" => return "MemoryChunk.Mint8signed" | "mint8u" => return "MemoryChunk.Mint8unsigned"
  | "mint16s" => return "MemoryChunk.Mint16signed"
  | "mint16u" => return "MemoryChunk.Mint16unsigned"
  | "mint32" => return "MemoryChunk.Mint32" | "mint64" => return "MemoryChunk.Mint64"
  | "mfloat32" => return "MemoryChunk.Mfloat32" | "mfloat64" => return "MemoryChunk.Mfloat64"
  | "many32" => return "MemoryChunk.Many32" | "many64" => return "MemoryChunk.Many64"
  | a => throw s!"unknown memory chunk '{a}'"

def gSignature (e : Sexp) : G String := do
  let a ← lift (tagged "sig" e)
  return s!"(\{ sigArgs := {← gList gXType (← lift (nth a 0))}, sigRes := {← gXType (← lift (nth a 1))}, sigCc := {← gCallconv (← lift (nth a 2))} } : Signature)"

/-- Share a C type: the first occurrence of a printed type gets a name `T<n>`. -/
def share (s : String) : G String := do
  let (m, decls) ← get
  match m.get? s with
  | some n => return n
  | none =>
      let n := s!"T{decls.size}"
      set (m.insert s n, decls.push s!"def {n} : CType := {s}")
      return n

partial def gCType (e : Sexp) : G String := do
  let a := args e
  let s ← match ← lift (head e) with
    | "void" => pure "CType.Tvoid"
    | "int" => pure s!"CType.Tint {← gIntsize (← lift (nth a 0))} {← gSignedness (← lift (nth a 1))} {← gAttr (← lift (nth a 2))}"
    | "long" => pure s!"CType.Tlong {← gSignedness (← lift (nth a 0))} {← gAttr (← lift (nth a 1))}"
    | "float" => pure s!"CType.Tfloat {← gFloatsize (← lift (nth a 0))} {← gAttr (← lift (nth a 1))}"
    | "ptr" => pure s!"CType.Tpointer {← gCType (← lift (nth a 0))} {← gAttr (← lift (nth a 1))}"
    | "array" => pure s!"CType.Tarray {← gCType (← lift (nth a 0))} {← gInt (← lift (nth a 1))} {← gAttr (← lift (nth a 2))}"
    | "fun" => pure s!"CType.Tfunction {← gList gCType (← lift (nth a 0))} {← gCType (← lift (nth a 1))} {← gCallconv (← lift (nth a 2))}"
    | "struct" => pure s!"CType.Tstruct {← gPos (← lift (nth a 0))} {← gAttr (← lift (nth a 1))}"
    | "union" => pure s!"CType.Tunion {← gPos (← lift (nth a 0))} {← gAttr (← lift (nth a 1))}"
    | t => throw s!"unknown type '{t}'"
  share s

def gMember (e : Sexp) : G String := do
  let a := args e
  match ← lift (head e) with
  | "plain" => return s!"Member.Member_plain {← gPos (← lift (nth a 0))} {← gCType (← lift (nth a 1))}"
  | "bitfield" =>
      return s!"Member.Member_bitfield {← gPos (← lift (nth a 0))} {← gIntsize (← lift (nth a 1))} {← gSignedness (← lift (nth a 2))} {← gAttr (← lift (nth a 3))} {← gInt (← lift (nth a 4))} {← gBool (← lift (nth a 5))}"
  | t => throw s!"unknown member '{t}'"

def gComposite (e : Sexp) : G String := do
  let a ← lift (tagged "composite" e)
  let su ← match ← lift (expectAtom (← lift (nth a 1))) with
    | "struct" => pure "StructOrUnion.Struct"
    | "union" => pure "StructOrUnion.Union"
    | s => throw s!"unknown struct_or_union '{s}'"
  return s!"CompositeDefinition.Composite {← gPos (← lift (nth a 0))} {su} {← gListWith (listLitFill 4) gMember (← lift (nth a 2))} {← gAttr (← lift (nth a 3))}"

def gExtFun (e : Sexp) : G String := do
  let a := args e
  let s ← match ← lift (head e) with
    | "ef_external" => pure s!"ExternalFunction.EF_external {strLit (← lift (expectStr (← lift (nth a 0))))} {← gSignature (← lift (nth a 1))}"
    | "ef_builtin" => pure s!"ExternalFunction.EF_builtin {strLit (← lift (expectStr (← lift (nth a 0))))} {← gSignature (← lift (nth a 1))}"
    | "ef_runtime" => pure s!"ExternalFunction.EF_runtime {strLit (← lift (expectStr (← lift (nth a 0))))} {← gSignature (← lift (nth a 1))}"
    | "ef_vload" => pure s!"ExternalFunction.EF_vload {← gChunk (← lift (nth a 0))}"
    | "ef_vstore" => pure s!"ExternalFunction.EF_vstore {← gChunk (← lift (nth a 0))}"
    | "ef_malloc" => pure "ExternalFunction.EF_malloc"
    | "ef_free" => pure "ExternalFunction.EF_free"
    | "ef_memcpy" => pure s!"ExternalFunction.EF_memcpy {← gInt (← lift (nth a 0))} {← gInt (← lift (nth a 1))}"
    | "ef_annot" => pure s!"ExternalFunction.EF_annot {← gPos (← lift (nth a 0))} {strLit (← lift (expectStr (← lift (nth a 1))))} {← gList gTyp (← lift (nth a 2))}"
    | "ef_annot_val" => pure s!"ExternalFunction.EF_annot_val {← gPos (← lift (nth a 0))} {strLit (← lift (expectStr (← lift (nth a 1))))} {← gTyp (← lift (nth a 2))}"
    | "ef_inline_asm" => pure s!"ExternalFunction.EF_inline_asm {strLit (← lift (expectStr (← lift (nth a 0))))} {← gSignature (← lift (nth a 1))} {← gList (fun x => do return strLit (← lift (expectStr x))) (← lift (nth a 2))}"
    | "ef_debug" => pure s!"ExternalFunction.EF_debug {← gPos (← lift (nth a 0))} {← gPos (← lift (nth a 1))} {← gList gTyp (← lift (nth a 2))}"
    | t => throw s!"unknown external function '{t}'"
  return paren s

def gVal (e : Sexp) : G String := do
  let a := args e
  let s ← match ← lift (head e) with
    | "vundef" => pure "Val.Vundef"
    | "vint" => pure s!"Val.Vint (Wrd.repr 32 {← gInt (← lift (nth a 0))})"
    | "vlong" => pure s!"Val.Vlong (Wrd.repr 64 {← gInt (← lift (nth a 0))})"
    | "vfloat" => pure s!"Val.Vfloat (CFloat.ofBits (Wrd.repr 64 {← gInt (← lift (nth a 0))}))"
    | "vsingle" => pure s!"Val.Vsingle (CFloat32.ofBits (Wrd.repr 32 {← gInt (← lift (nth a 0))}))"
    | "vptr" => pure s!"Val.Vptr {← gPos (← lift (nth a 0))} (Ptrofs.repr {← gInt (← lift (nth a 1))})"
    | t => throw s!"unknown value '{t}'"
  return paren s

def gUnop (e : Sexp) : G String := do
  match ← lift (expectAtom e) with
  | "notbool" => return "UnaryOperation.Onotbool" | "notint" => return "UnaryOperation.Onotint"
  | "neg" => return "UnaryOperation.Oneg" | "absfloat" => return "UnaryOperation.Oabsfloat"
  | a => throw s!"unknown unary operator '{a}'"

def gBinop (e : Sexp) : G String := do
  let n ← match ← lift (expectAtom e) with
    | "add" => pure "Oadd" | "sub" => pure "Osub" | "mul" => pure "Omul"
    | "div" => pure "Odiv" | "mod" => pure "Omod" | "and" => pure "Oand"
    | "or" => pure "Oor" | "xor" => pure "Oxor" | "shl" => pure "Oshl"
    | "shr" => pure "Oshr" | "eq" => pure "Oeq" | "ne" => pure "One"
    | "lt" => pure "Olt" | "gt" => pure "Ogt" | "le" => pure "Ole" | "ge" => pure "Oge"
    | a => throw s!"unknown binary operator '{a}'"
  return s!"BinaryOperation.{n}"

def gBitfield (e : Sexp) : G String := do
  let a := args e
  match ← lift (head e) with
  | "full" => return "Bitfield.Full"
  | "bits" => return s!"(Bitfield.Bits {← gIntsize (← lift (nth a 0))} {← gSignedness (← lift (nth a 1))} {← gInt (← lift (nth a 2))} {← gInt (← lift (nth a 3))})"
  | t => throw s!"unknown bitfield '{t}'"

mutual

partial def gExpr (e : Sexp) : G String := do
  let a := args e
  let x (i : Nat) : G Sexp := lift (nth a i)
  let s ← match ← lift (head e) with
    | "val" => pure s!"Expr.Eval {← gVal (← x 0)} {← gCType (← x 1)}"
    | "var" => pure s!"Expr.Evar {← gPos (← x 0)} {← gCType (← x 1)}"
    | "field" => pure s!"Expr.Efield {← gExpr (← x 0)} {← gPos (← x 1)} {← gCType (← x 2)}"
    | "valof" => pure s!"Expr.Evalof {← gExpr (← x 0)} {← gCType (← x 1)}"
    | "deref" => pure s!"Expr.Ederef {← gExpr (← x 0)} {← gCType (← x 1)}"
    | "addrof" => pure s!"Expr.Eaddrof {← gExpr (← x 0)} {← gCType (← x 1)}"
    | "unop" => pure s!"Expr.Eunop {← gUnop (← x 0)} {← gExpr (← x 1)} {← gCType (← x 2)}"
    | "binop" => pure s!"Expr.Ebinop {← gBinop (← x 0)} {← gExpr (← x 1)} {← gExpr (← x 2)} {← gCType (← x 3)}"
    | "cast" => pure s!"Expr.Ecast {← gExpr (← x 0)} {← gCType (← x 1)}"
    | "seqand" => pure s!"Expr.Eseqand {← gExpr (← x 0)} {← gExpr (← x 1)} {← gCType (← x 2)}"
    | "seqor" => pure s!"Expr.Eseqor {← gExpr (← x 0)} {← gExpr (← x 1)} {← gCType (← x 2)}"
    | "cond" => pure s!"Expr.Econdition {← gExpr (← x 0)} {← gExpr (← x 1)} {← gExpr (← x 2)} {← gCType (← x 3)}"
    | "sizeof" => pure s!"Expr.Esizeof {← gCType (← x 0)} {← gCType (← x 1)}"
    | "alignof" => pure s!"Expr.Ealignof {← gCType (← x 0)} {← gCType (← x 1)}"
    | "assign" => pure s!"Expr.Eassign {← gExpr (← x 0)} {← gExpr (← x 1)} {← gCType (← x 2)}"
    | "assignop" => pure s!"Expr.Eassignop {← gBinop (← x 0)} {← gExpr (← x 1)} {← gExpr (← x 2)} {← gCType (← x 3)} {← gCType (← x 4)}"
    | "postincr" =>
        let d ← match ← lift (expectAtom (← x 0)) with
          | "incr" => pure "IncrOrDecr.Incr"
          | "decr" => pure "IncrOrDecr.Decr"
          | s => throw s!"unknown incr_or_decr '{s}'"
        pure s!"Expr.Epostincr {d} {← gExpr (← x 1)} {← gCType (← x 2)}"
    | "comma" => pure s!"Expr.Ecomma {← gExpr (← x 0)} {← gExpr (← x 1)} {← gCType (← x 2)}"
    | "call" => pure s!"Expr.Ecall {← gExpr (← x 0)} {← gExprlist (← x 1)} {← gCType (← x 2)}"
    | "builtin" => pure s!"Expr.Ebuiltin {← gExtFun (← x 0)} {← gList gCType (← x 1)} {← gExprlist (← x 2)} {← gCType (← x 3)}"
    | "loc" => pure s!"Expr.Eloc {← gPos (← x 0)} (Ptrofs.repr {← gInt (← x 1)}) {← gBitfield (← x 2)} {← gCType (← x 3)}"
    | "paren" => pure s!"Expr.Eparen {← gExpr (← x 0)} {← gCType (← x 1)} {← gCType (← x 2)}"
    | t => throw s!"unknown expression '{t}'"
  return paren s

partial def gExprlist (e : Sexp) : G String := do
  let l ← lift (expectNode e)
  let mut out := "Exprlist.Enil"
  for x in l.reverse do
    out := s!"(Exprlist.Econs {← gExpr x} {out})"
  return out

end

mutual

partial def gStmt (ind : Nat) (e : Sexp) : G String := do
  let a := args e
  let x (i : Nat) : G Sexp := lift (nth a i)
  let nl := "\n" ++ "".pushn ' ' (ind + 2)
  let s ← match ← lift (head e) with
    | "skip" => pure "Statement.Sskip"
    | "do" => pure s!"Statement.Sdo {← gExpr (← x 0)}"
    | "seq" => pure s!"Statement.Ssequence{nl}{← gStmt (ind + 2) (← x 0)}{nl}{← gStmt (ind + 2) (← x 1)}"
    | "if" => pure s!"Statement.Sifthenelse {← gExpr (← x 0)}{nl}{← gStmt (ind + 2) (← x 1)}{nl}{← gStmt (ind + 2) (← x 2)}"
    | "while" => pure s!"Statement.Swhile {← gExpr (← x 0)}{nl}{← gStmt (ind + 2) (← x 1)}"
    | "dowhile" => pure s!"Statement.Sdowhile {← gExpr (← x 0)}{nl}{← gStmt (ind + 2) (← x 1)}"
    | "for" => pure s!"Statement.Sfor{nl}{← gStmt (ind + 2) (← x 0)}{nl}{← gExpr (← x 1)}{nl}{← gStmt (ind + 2) (← x 2)}{nl}{← gStmt (ind + 2) (← x 3)}"
    | "break" => pure "Statement.Sbreak"
    | "continue" => pure "Statement.Scontinue"
    | "return" =>
        if a.size == 0 then pure "Statement.Sreturn none"
        else pure s!"Statement.Sreturn (some {← gExpr (← x 0)})"
    | "switch" => pure s!"Statement.Sswitch {← gExpr (← x 0)}{nl}{← gLbl (ind + 2) (← x 1)}"
    | "label" => pure s!"Statement.Slabel {← gPos (← x 0)}{nl}{← gStmt (ind + 2) (← x 1)}"
    | "goto" => pure s!"Statement.Sgoto {← gPos (← x 0)}"
    | t => throw s!"unknown statement '{t}'"
  return paren s

partial def gLbl (ind : Nat) (e : Sexp) : G String := do
  let l ← lift (expectNode e)
  let nl := "\n" ++ "".pushn ' ' (ind + 2)
  let mut out := "LabeledStatements.LSnil"
  for c in l.reverse do
    let ca := args c
    match ← lift (head c) with
    | "default" =>
        out := s!"(LabeledStatements.LScons none{nl}{← gStmt (ind + 2) (← lift (nth ca 0))}{nl}{out})"
    | "case" =>
        out := s!"(LabeledStatements.LScons (some {← gInt (← lift (nth ca 0))}){nl}{← gStmt (ind + 2) (← lift (nth ca 1))}{nl}{out})"
    | t => throw s!"unknown labeled statement '{t}'"
  return out

end

def gInitData (e : Sexp) : G String := do
  let a := args e
  let x (i : Nat) : G Sexp := lift (nth a i)
  let s ← match ← lift (head e) with
    | "i8" => pure s!"InitData.Init_int8 (Wrd.repr 32 {← gInt (← x 0)})"
    | "i16" => pure s!"InitData.Init_int16 (Wrd.repr 32 {← gInt (← x 0)})"
    | "i32" => pure s!"InitData.Init_int32 (Wrd.repr 32 {← gInt (← x 0)})"
    | "i64" => pure s!"InitData.Init_int64 (Wrd.repr 64 {← gInt (← x 0)})"
    | "f32" => pure s!"InitData.Init_float32 (CFloat32.ofBits (Wrd.repr 32 {← gInt (← x 0)}))"
    | "f64" => pure s!"InitData.Init_float64 (CFloat.ofBits (Wrd.repr 64 {← gInt (← x 0)}))"
    | "space" => pure s!"InitData.Init_space {← gInt (← x 0)}"
    | "addrof" => pure s!"InitData.Init_addrof {← gPos (← x 0)} (Ptrofs.repr {← gInt (← x 1)})"
    | t => throw s!"unknown init_data '{t}'"
  return paren s

def gParam (e : Sexp) : G String := do
  let l ← lift (expectNode e)
  return s!"({← gPos (← lift (nth l 0))}, {← gCType (← lift (nth l 1))})"

def sanitize (s : String) : String :=
  s.map fun c => if c.isAlphanum then c else '_'

def main (argv0 : List String) : IO UInt32 := do
  -- `--scm-extract` (used by `tools/scm-extract.sh`): also emit `names` (the
  -- exporter's identifier table) and `set_option maxRecDepth` (large programs)
  let ext := argv0.contains "--scm-extract"
  -- `--first-unused N` (any-client libraries, docs/calldag/ANY_CLIENT.md): emit
  -- `firstUnused := N` instead of the exporter's bound
  -- (`N` must be at least the exporter's bound, `1 +` the largest identifier of the program,
  -- `128` with name-based identifiers, for which `tools/scm-extract.sh --name-ids` also requires
  -- `N` in `[128, 4095]` or `[65536, 131071]`, where no name is encoded)
  let rec fuOpt : List String → Option String × List String
    | ["--first-unused"] => (some "", [])
    | "--first-unused" :: n :: rest => let (_, r) := fuOpt rest; (some n, r)
    | x :: rest => let (o, r) := fuOpt rest; (o, x :: r)
    | [] => (none, [])
  let (fuArg, argv1) := fuOpt argv0
  let fuOverride : Option Nat ← match fuArg with
    | none => pure none
    | some n => match n.toNat? with
      | some k => if k > 0 then pure (some k) else do
          IO.eprintln s!"csyntax2lean: --first-unused must be positive: {n}"; return 2
      | none => do IO.eprintln s!"csyntax2lean: --first-unused needs a number: '{n}'"; return 2
  let argv := argv1.filter (· != "--scm-extract")
  let (path, ns, imp) ← match argv with
    | [p, n] => pure (p, n, "CompCert.Cfrontend.Csyntax")
    | [p, n, i] => pure (p, n, i)
    | _ => do
        IO.eprintln "usage: csyntax2lean [--scm-extract] [--first-unused N] <file.sexp> <Namespace> [Import]"
        return 2
  let text ← IO.FS.readFile path
  let prog : Except String (String × Array String) := do
    let e ← Sexp.parse text
    let a ← tagged "program" e
    let fui₀ ← toNat (← nth (← tagged "first-unused-ident" (← nth a 1)) 0)
    if let some k := fuOverride then
      if k < fui₀ then
        throw s!"--first-unused {k} is below the exporter's bound {fui₀} (1 + the largest identifier of the program)"
    let fui := fuOverride.getD fui₀
    let names ← mapList (fun p => do
        let l ← expectNode p
        return (← toNat (← nth l 0), ← expectStr (← nth l 1)))
        (← nth (← tagged "names" (← nth a 2)) 0)
    let nameOf (i : Nat) : String := ((names.find? (·.1 == i)).map (·.2)).getD s!"id{i}"
    let body : G (Array String) := do
      let types ← gListWith (listLitLines 2) gComposite (← lift (nth (← lift (tagged "types" (← lift (nth a 3)))) 0))
      let defsE ← lift (expectNode (← lift (nth (← lift (tagged "defs" (← lift (nth a 4)))) 0)))
      let mut fnDecls := #[]
      let mut defs := #[]
      for d in defsE do
        let da := args d
        match ← lift (head d) with
        | "gfun" =>
            let id ← lift (toNat (← lift (nth da 0)))
            let fd ← lift (nth da 1)
            let fa := args fd
            match ← lift (head fd) with
            | "internal" =>
                let f ← lift (tagged "fn" (← lift (nth fa 0)))
                let ret ← gCType (← lift (nth f 0))
                let cc ← gCallconv (← lift (nth f 1))
                let ps ← gList gParam (← lift (nth f 2))
                let vs ← gList gParam (← lift (nth f 3))
                let b ← gStmt 2 (← lift (nth f 4))
                let n := s!"fn_{sanitize (nameOf id)}"
                fnDecls := fnDecls.push
                  s!"/-- `{nameOf id}` (identifier {id}). -/\ndef {n} : CompCert.Function :=\n  \{ fnReturn := {ret}\n    fnCallconv := {cc}\n    fnParams := {ps}\n    fnVars := {vs}\n    fnBody :=\n    {b} }"
                defs := defs.push s!"({id}, Globdef.Gfun (CFundef.Internal {n}))"
            | "external" =>
                let ef ← gExtFun (← lift (nth fa 0))
                let ta ← gList gCType (← lift (nth fa 1))
                let tr ← gCType (← lift (nth fa 2))
                let cc ← gCallconv (← lift (nth fa 3))
                defs := defs.push s!"({id}, Globdef.Gfun (CFundef.External {ef} {ta} {tr} {cc}))"
            | t => throw s!"unknown fundef '{t}'"
        | "gvar" =>
            let id ← lift (toNat (← lift (nth da 0)))
            let gv ← lift (tagged "globvar" (← lift (nth da 1)))
            let info ← gCType (← lift (nth gv 0))
            let init ← gListWith (listLitFill 8) gInitData (← lift (nth gv 1))
            let ro ← gBool (← lift (nth gv 2))
            let vol ← gBool (← lift (nth gv 3))
            let one := s!"({id}, Globdef.Gvar (\{ gvarInfo := {info}, gvarInit := {init}, gvarReadonly := {ro}, gvarVolatile := {vol} } : Globvar CType))"
            -- a long entry: one field per line (a wrapped initialiser then ends its own line: no field, which the
            -- parser checks for its column, follows the end of the list on its line)
            defs := defs.push <| if one.utf8ByteSize ≤ wrapWidth then one else
              s!"({id}, Globdef.Gvar (\{\n      gvarInfo := {info}\n      gvarInit := {init}\n      gvarReadonly := {ro}\n      gvarVolatile := {vol} } : Globvar CType))"
        | t => throw s!"unknown global definition '{t}'"
      let pub ← gListWith (listLitFill 2) gPos (← lift (nth (← lift (tagged "public" (← lift (nth a 5)))) 0))
      let mainId ← gPos (← lift (nth (← lift (tagged "main" (← lift (nth a 6)))) 0))
      let defsStr := "[\n  " ++ ",\n  ".intercalate defs.toList ++ "]"
      return fnDecls ++ #[
        s!"def types : List CompositeDefinition := {types}",
        s!"def defs : List (Ident × Globdef CFundefC CType) := {defsStr}",
        s!"def pub : List Ident := {pub}",
        s!"def mainId : Ident := {mainId}",
        s!"def firstUnused : Ident := {fui}"]
    let (decls, (_, tyDecls)) ← body.run ({}, #[])
    let namesStr := "\n".intercalate (names.map fun (i, s) => s!"  {i} {s}")
    let namesDecl := if ext then
        #["/-- The exporter's identifier table (identifier, C name). -/\n" ++
          "def names : List (Ident × String) := [\n  " ++
          ",\n  ".intercalate (names.map fun (i, s) => s!"({i}, {strLit s})") ++ "]"]
      else #[]
    return (namesStr, tyDecls ++ decls ++ namesDecl)
  match prog with
  | .error msg =>
      IO.eprintln s!"csyntax2lean: {msg}"
      return 1
  | .ok (namesStr, decls) =>
      IO.println s!"import {imp}\n"
      let file := ((path.splitOn "/").getLast!.replace "/-" "/ -").replace "-/" "- /"
      -- Build time (track compile-perf, sub-track srcgen): the compiled code of each definition in one piece
      -- (`compiler.extract_closed false`: no auxiliary declaration per closed subterm; the `.olean` is half as
      -- large, its compilation 30 % faster) and no linter (generated text). Neither changes a declaration given
      -- to the kernel.
      let buildOpts := "-- build time: compiled code without closed-term extraction, no linter (generated text)\n" ++
        "set_option compiler.extract_closed false\nset_option linter.all false\n"
      if ext then
        IO.println s!"/-!\nGenerated by `tests/csyntax2lean.lean` (via `tools/scm-extract.sh`) from `{file}`\n(exporter `tools/csyntax2sexp-x86`, x86_64 configuration).  Do not edit by hand.\n\nIdentifiers:\n{namesStr}\n-/\n"
        IO.println s!"namespace {ns}\n\nopen CompCert\n\nset_option maxRecDepth 100000\n{buildOpts}"
      else
        IO.println s!"/-!\nGenerated by `tests/csyntax2lean.lean` from `{file}`\n(exporter `tools/csyntax2sexp`).  Do not edit by hand.\n\nIdentifiers:\n{namesStr}\n-/\n"
        IO.println s!"namespace {ns}\n\nopen CompCert\n\n{buildOpts}"
      for d in decls do
        IO.println d
        IO.println ""
      IO.println s!"end {ns}"
      return 0
