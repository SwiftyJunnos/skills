/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.AST

/-!
# Name-based identifiers: the encoding of a C name as an identifier

This module is part of the **trusted base** of the C-level results
(`docs/TOOLCHAIN.md`, "Trusted base"): definitions only, no proof.  The
trusted definitions of `CsemTCB` designate a C function (and a library
composite) by its **C name** `f`, through the identifier `ofString f`.

The C programs of the results are exported with CompCert's name-based
identifiers (`tools/scm-extract.sh --name-ids`, which runs the exporter with
`-canonical-idents`, i.e. `Camlcoq.use_canonical_atoms`): the identifier of a
name is then `Camlcoq.pos_of_string` of the name, independently of the rest of
the program.  `ofString` is that function (`Camlcoq.append_char_pos`):

* starting from `1`, the bytes of the name are appended from the last one to
  the first one, each in the low bits of the number built so far (so the first
  byte ends in the lowest bits, and the initial `1` is the highest bit);
* digits, lower- and upper-case letters and `_` are appended as a 6-bit code
  (`0-9` ↦ `0..9`, `a-z` ↦ `10..35`, `A-Z` ↦ `36..61`, `_` ↦ `62`): the number
  `p` becomes `code + 64 * p`;
* any other byte `c` is appended as the 6-bit escape `63` followed by its 8 bits:
  `p` becomes `63 + 64 * (c + 256 * p)`.

What a reader trusts: that the exporter run with `-canonical-idents` gives
every global of the program (function, variable, composite tag) the
identifier `ofString` of its C name (the name after CompCert's elaborator,
which renames a non-public name clashing with an earlier one, `x` ↦ `x__1`).
CompCert's identifiers consist of `A-Z a-z 0-9 _ $` (its lexer has no
universal character names and rejects non-ASCII names), so reading characters
(`Char.toNat`) is reading the bytes, and `$` is the only escaped character that
can occur; `tests/calldag/TcbProvenance.lean` checks that the names written in
the trusted statements are ASCII.  Checked, not trusted:
each generated program's identifier table is exactly this encoding
(`<Mod>.names_canonical`, `NameIdent.Canonical`), and `ofString` is
injective on ASCII names, positive, and never in the range of the temporaries
of the toolchain (`SafeCompCert.NameIdentFacts`).
-/

namespace SafeCompCert.NameIdent

open CompCert

/-- The 6-bit code of a byte that `Camlcoq.pos_of_string` appends without
escape (`0-9`, `a-z`, `A-Z`, `_`), if any. -/
def compactCode (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 122 then some (c - 97 + 10)
  else if 65 ≤ c ∧ c ≤ 90 then some (c - 65 + 36)
  else if c = 95 then some 62
  else none

/-- `Camlcoq.append_char_pos c p`: append the byte `c` to the number `p`. -/
def appendByte (c : Nat) (p : Nat) : Nat :=
  match compactCode c with
  | some k => k + 64 * p
  | none => 63 + 64 * (c % 256 + 256 * p)

/-- `Camlcoq.pos_of_string` on the list of the bytes of a name. -/
def ofBytes : List Nat → Nat
  | [] => 1
  | c :: cs => appendByte c (ofBytes cs)

/-- **The identifier of the C name `s`** under name-based identifiers
(`-canonical-idents`). -/
def ofString (s : String) : Ident :=
  ofBytes (s.toList.map Char.toNat)

end SafeCompCert.NameIdent
