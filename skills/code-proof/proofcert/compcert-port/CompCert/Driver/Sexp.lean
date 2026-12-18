/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It was written for the port (it
translates no CompCert file).

Copyright (c) 2026 Meta Platforms, Inc. and affiliates.

This file is free software; you can redistribute it and/or modify it under the terms of the
GNU Lesser General Public License as published by the Free Software Foundation, either
version 2.1 of the License, or (at your option) any later version (compcert-port/COPYING.LGPL-2.1 of this package).
It is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied
warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the License for more details.
Written from 2026-08-31 to 2026-10-23 (dates of the history of this file in the development repository).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Csyntax

/-!
# S-expressions

A minimal reader, used to load CompCert C programs produced by
`tools/csyntax2sexp` (our fork of `export/ExportCsyntax.ml`).

Three kinds of token, matching what the exporter prints: bare atoms
(`void`, `I32`, `signed`, `t`, `-42`, `1234`), quoted strings with C-style
escapes, and parenthesised nodes.
-/

namespace CompCert

inductive Sexp where
  | atom (s : String)
  | str (s : String)
  | node (l : Array Sexp)
  deriving Inhabited

namespace Sexp

/-- Byte offsets into a `String`.  Lean 4's `String.Pos` is indexed by the
    string it points into; the plain offset type is `String.Pos.Raw`. -/
private abbrev Pos := String.Pos.Raw

@[inline] private def atEnd (s : String) (i : Pos) : Bool := String.Pos.Raw.atEnd s i
@[inline] private def chr (s : String) (i : Pos) : Char := String.Pos.Raw.get s i
@[inline] private def nxt (s : String) (i : Pos) : Pos := String.Pos.Raw.next s i

private def isDelim (c : Char) : Bool := c == '(' || c == ')' || c == '"'
private def isSpace (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

private partial def skipSpace (s : String) (i : Pos) : Pos :=
  if atEnd s i then i
  else if isSpace (chr s i) then skipSpace s (nxt s i) else i

/-- Read a quoted string, decoding `\\`, `\"`, `\n`, `\t`, `\r` and `\xHH`. -/
private partial def readString (s : String) (i : Pos) (acc : String) :
    Except String (String × Pos) :=
  if atEnd s i then .error "unterminated string"
  else
    let c := chr s i
    if c == '"' then .ok (acc, nxt s i)
    else if c == '\\' then
      let j := nxt s i
      if atEnd s j then .error "unterminated escape"
      else
        let e := chr s j
        if e == 'x' then
          let h1 := nxt s j
          let h2 := nxt s h1
          if atEnd s h2 then .error "unterminated \\x escape"
          else
            let hex (ch : Char) : Option Nat :=
              if ch.isDigit then some (ch.toNat - '0'.toNat)
              else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10)
              else if 'A' ≤ ch && ch ≤ 'F' then some (ch.toNat - 'A'.toNat + 10)
              else none
            match hex (chr s h1), hex (chr s h2) with
            | some a, some b => readString s (nxt s h2) (acc.push (Char.ofNat (a * 16 + b)))
            | _, _ => .error "bad \\x escape"
        else
          let d := match e with
                   | 'n' => '\n' | 't' => '\t' | 'r' => '\r'
                   | other => other
          readString s (nxt s j) (acc.push d)
    else readString s (nxt s i) (acc.push c)

private partial def readAtom (s : String) (i : Pos) (acc : String) : String × Pos :=
  if atEnd s i then (acc, i)
  else
    let c := chr s i
    if isSpace c || isDelim c then (acc, i) else readAtom s (nxt s i) (acc.push c)

mutual

private partial def parseOne (s : String) (i : Pos) : Except String (Sexp × Pos) :=
  let i := skipSpace s i
  if atEnd s i then .error "unexpected end of input"
  else
    let c := chr s i
    if c == '(' then do
      let (l, j) ← parseMany s (nxt s i) #[]
      return (.node l, j)
    else if c == ')' then .error "unexpected ')'"
    else if c == '"' then do
      let (t, j) ← readString s (nxt s i) ""
      return (.str t, j)
    else
      let (a, j) := readAtom s i ""
      if a.isEmpty then .error s!"unexpected character '{c}'" else .ok (.atom a, j)

private partial def parseMany (s : String) (i : Pos) (acc : Array Sexp) :
    Except String (Array Sexp × Pos) :=
  let i := skipSpace s i
  if atEnd s i then .error "unterminated '('"
  else if chr s i == ')' then .ok (acc, nxt s i)
  else do
    let (e, j) ← parseOne s i
    parseMany s j (acc.push e)

end

/-- Parse a whole file: exactly one s-expression, trailing whitespace allowed. -/
def parse (s : String) : Except String Sexp := do
  let (e, i) ← parseOne s 0
  let i := skipSpace s i
  if atEnd s i then return e else .error "trailing input after the s-expression"

/-! ## Accessors -/

def expectAtom : Sexp → Except String String
  | .atom a => .ok a
  | _ => .error "expected an atom"

def expectStr : Sexp → Except String String
  | .str a => .ok a
  | _ => .error "expected a string"

def expectNode : Sexp → Except String (Array Sexp)
  | .node l => .ok l
  | _ => .error "expected a node"

/-- A node whose head is the atom `tag`, returning its arguments. -/
def tagged (tag : String) : Sexp → Except String (Array Sexp)
  | .node l =>
      match l[0]? with
      | some (Sexp.atom a) =>
          if a == tag then .ok (l.extract 1 l.size)
          else .error s!"expected '{tag}', found '{a}'"
      | _ => .error s!"expected '{tag}'"
  | _ => .error s!"expected '{tag}'"

/-- The head tag of a node, or the atom itself for a bare atom. -/
def head : Sexp → Except String String
  | .atom a => .ok a
  | .node l =>
      match l[0]? with
      | some (Sexp.atom a) => .ok a
      | some _ => .error "node head is not an atom"
      | none => .error "empty node"
  | .str _ => .error "expected an atom or a node"

/-- Arguments of a node (empty for a bare atom, so that nullary constructors
    can be written either `foo` or `(foo)`). -/
def args : Sexp → Array Sexp
  | .node l => if 0 < l.size then l.extract 1 l.size else #[]
  | _ => #[]

def nth (l : Array Sexp) (i : Nat) : Except String Sexp :=
  if h : i < l.size then .ok l[i] else .error s!"missing argument {i}"

def toInt (e : Sexp) : Except String Int := do
  let a ← expectAtom e
  match a.toInt? with
  | some n => return n
  | none => .error s!"expected an integer, found '{a}'"

def toNat (e : Sexp) : Except String Nat := do
  let n ← toInt e
  if n ≥ 0 then return n.toNat else .error s!"expected a non-negative integer, found {n}"

def toBool (e : Sexp) : Except String Bool := do
  match ← expectAtom e with
  | "t" => return true
  | "f" => return false
  | a => .error s!"expected 't' or 'f', found '{a}'"

/-- Decode every element of a node. -/
def mapList {α : Type} (f : Sexp → Except String α) (e : Sexp) : Except String (List α) := do
  let l ← expectNode e
  l.foldlM (fun acc x => do let v ← f x; return v :: acc) [] |>.map List.reverse

end Sexp
end CompCert
