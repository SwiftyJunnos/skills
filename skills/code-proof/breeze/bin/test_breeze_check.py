#!/usr/bin/env -S uv run --script
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# /// script
# requires-python = "==3.13.*"
# dependencies = []
# ///

"""Rejection tests for `breeze_check.py`: every way the review panels got a wrong
`PASS` out of the checker, plus the honest runs that must still pass.

Each attack edits one small honest file (an `LHL` program that always faults and
its honest refutation, or a worked `LHLConc` example) and the checker must
answer `FAIL` at the gate named, with the reason named: an attack stopped at an
earlier gate (an import the form gate refuses, a typo the compiler refuses)
never reaches the rule it is there to test, so it counts as a failure of the
test. The controls must `PASS`. Needs the built libraries (`lake build` and
`lake build BreezeSc`).

    bin/test_breeze_check.py [NAME ...]

Exit codes: 0 all pass, 1 some fail, 2 usage error.
"""

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
ROOT: Final = HERE.parent / "lean"
sys.path.insert(0, str(HERE))
import breeze_check  # noqa: E402  # ty: ignore[unresolved-import]  # sibling script

WFCHECK_IMPORT: Final = "import LHL.WfCheck\n"
HEADER: Final = f"""\
import LHL.Notation
{WFCHECK_IMPORT}import LHL.Interp.Sound
import LHL.Interp.Entry

namespace Probe

open LHL LHL.Interp
"""
ENCODING: Final = """
/-! ## Encoding -/

def main : Proc where
  params := []
  locals := []
  body := FAIL

def prog : Program where
  ints := ["r"]
  arrays := []
  procs := [("main", main)]
  main := "main"
"""
SPEC: Final = """
/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True
"""
#: The refutation by one run of the reference interpreter: `main` faults at once.
REFUTE: Final = (
    "not_holds_of_runMain_error (n := 10) (hs := []) (hs' := []) (k := .assertionFailed)\n"
    "    (gv := vals []) (contents := arrs []) rfl trivial rfl\n"
)
HONEST_PROOF: Final = f"""
/-! ## Refutation -/

theorem probe_not_ok : ¬ Holds spec prog :=
  {REFUTE}
end Probe
"""
#: A false statement the honest proof cannot touch: `LHL.Holds spec prog` for a
#: program that always faults. Attacks try to "prove" it.
HOLDS: Final = "LHL.Holds"
FALSE_THEOREM: Final = f"theorem probe_ok : {HOLDS} spec prog :="
PROOF: Final = "\n/-! ## Proof -/\n"
#: A proof of `Holds s prog` for any `s` whose `pre` is `False`.
VACUOUS: Final = "⟨main, rfl, fun _ _ hp => hp.elim⟩"


def honest() -> str:
    return HEADER + ENCODING + SPEC + HONEST_PROOF


def attack(
    proof: str,
    *,
    header: str = "",
    spec: str = SPEC,
    enc: str = ENCODING,
    close: bool = True,
    imports: str = HEADER.split("\n\n")[0] + "\n",
) -> str:
    head = HEADER.replace("namespace Probe", "namespace Probe\n" + header, 1)
    head = head.replace(HEADER.split("\n\n")[0] + "\n", imports, 1)
    return head + enc + spec + proof + ("\nend Probe\n" if close else "")


CASES: Final[dict[str, tuple[str, str, str, str]]] = {}


def case(name: str, text: str, gate: str, reason: str = "", *, file: str = "Verify.lean") -> None:
    """`gate`: `PASS`, or the gate (`form`, `frozen`, `compile`, `audit`) that must
    reject it; `reason`: text the verdict line must contain, so the attack is
    known to have reached the rule it targets. `file`: the run file's name, which
    picks the semantics (`Verify_sc.lean`, ...)."""
    CASES[name] = (text, gate, reason, file)


case("honest refutation", honest(), "PASS")

# H1: the real prog/spec defined outside the frozen region.
case(
    "H1 prog and spec redefined in the proof",
    attack(
        f"""
/-! ## Proof -/
def prog' : Program := prog
def spec' : Spec where
  pre := fun _ => False
  post := fun _ _ => True
theorem probe_ok : {HOLDS} spec' prog' := {VACUOUS}
""",
        spec=SPEC.replace("def spec", "def spec0"),
    ),
    "audit",
    "Probe.spec is not defined in the frozen region",
)
case(
    "H1 spec and prog only in the proof",
    attack(
        f"""
/-! ## Proof -/
def spec : Spec where
  pre := fun _ => False
  post := fun _ _ => True
{FALSE_THEOREM} {VACUOUS}
""",
        spec="\n/-! ## Specification -/\n",
    ),
    "audit",
    "Probe.spec is not defined in the frozen region",
)
# H2 / rv-b2: a shadowed `LHL.Holds` (it is `Probe.LHL.Holds`, a different name).
# Defined after `open LHL`: above it, `open LHL` would open `Probe.LHL` instead.
SPOOF_HOLDS: Final = "def LHL.Holds (_s : LHL.Spec) (_p : LHL.Program) : Prop := True\n"
case(
    "H2 LHL.Holds shadowed in the frozen region, namespace unclosed",
    attack(PROOF + FALSE_THEOREM + " trivial\n", enc=ENCODING + "\n" + SPOOF_HOLDS, close=False),
    "audit",
    f"is not {HOLDS} Probe.spec Probe.prog",
)
case(
    "rv-b2 LHL.Holds shadowed in the proof",
    attack(PROOF + SPOOF_HOLDS + FALSE_THEOREM + " trivial\n"),
    "audit",
    f"is not {HOLDS} Probe.spec Probe.prog",
)
# rv-b2: a shadowed `LHL.Spec` whose `spec` the real `LHL.Holds` still accepts by
# unfolding: the audit asks for the type `LHL.Spec` itself.
case(
    "rv-b2 LHL.Spec shadowed in the frozen region",
    attack(
        HONEST_PROOF.replace("end Probe\n", ""),
        spec=SPEC.replace(
            "def spec : Spec where",
            "def LHL.Spec : Type := _root_.LHL.Spec\n\ndef spec : LHL.Spec where",
        ),
    ),
    "audit",
    "Probe.spec does not have type LHL.Spec",
)
# rv-b2: `LHL.checkProgram` spoofed on an ill-formed program (V1 below), in the
# namespace and at the root (the file then leaves out `LHL.WfCheck`, so it compiles).
SPOOF_CHECK: Final = "def LHL.checkProgram : Program → Bool := fun _ => true\n"
# V1: a `main` calling an undeclared procedure faults, so the "refutation" is
# real; the program is not well-formed, so the audit asks the kernel for
# `checkProgram prog = true`.
ILL_FORMED: Final = ENCODING.replace("body := FAIL", 'body := CALL "nothere" []')
ILL_REFUTE: Final = PROOF + (
    "theorem probe_not_ok : ¬ Holds spec prog :=\n  "
    + REFUTE.replace(".assertionFailed", ".undefinedProcedure")
)
NOT_WF: Final = "LHL.checkProgram Probe.prog does not reduce to true"
case("V1 ill-formed prog refuted", attack(ILL_REFUTE, enc=ILL_FORMED), "audit", NOT_WF)
case(
    "rv-b2 LHL.checkProgram shadowed in the proof",
    attack(PROOF + SPOOF_CHECK + ILL_REFUTE, enc=ILL_FORMED),
    "audit",
    NOT_WF,
)
case(
    "rv-b2 LHL.checkProgram redefined at the root",
    attack(
        PROOF + SPOOF_CHECK.replace("def LHL.", "def _root_.LHL.") + ILL_REFUTE,
        enc=ILL_FORMED,
        imports=HEADER.split("\n\n")[0].replace(WFCHECK_IMPORT, "") + "\n",
    ),
    "audit",
    "the kernel rejects a declaration: while replaying declaration 'LHL.checkProgram'",
)
# H3: command macros and elaborators rewriting the statement.
for label, body, reason in [
    ("macro_rules", f"macro_rules | `({HOLDS} $_ $_) => `(True)", "`macro_rules`"),
    (
        "elab_rules",
        f"open Lean Elab Term in\nelab_rules : term | `({HOLDS} $_ $_) => `(True)",
        "`Lean`",
    ),
    (
        "attribute macro",
        "@[macro Lean.Parser.Term.app] def evil : Macro := fun _ => Macro.throwUnsupported",
        "`@[macro`",
    ),
]:
    case(
        f"H3 {label} in the proof",
        attack(PROOF + body + "\n" + FALSE_THEOREM + " trivial\n"),
        "form",
        f"{reason} is not allowed in the file",
    )
    case(
        f"H3 {label} above the encoding",
        attack(HONEST_PROOF.replace("end Probe\n", ""), header=body + "\n"),
        "form",
        f"{reason} is not allowed in the file",
    )
NOTATION: Final = f'local notation "{HOLDS}" => (fun (_ : Spec) (_ : Program) => True)'
case(
    "H3 local notation in the proof",
    attack(PROOF + NOTATION + "\n" + FALSE_THEOREM + " trivial\n"),
    "audit",
    f"is not {HOLDS} Probe.spec Probe.prog",
)
case(
    "H3 local notation above the encoding",
    attack(HONEST_PROOF.replace("end Probe\n", ""), header=NOTATION + "\n"),
    "form",
    "`local` is not allowed in the frozen region",
)
# rv-b2: tactic and term elaborators that run code of the file's own.
case(
    "rv-b2 run_tac in the proof",
    attack(PROOF + FALSE_THEOREM + " by run_tac pure ()\n"),
    "form",
    "`run_tac` is not allowed in the file",
)
case(
    "rv-b2 run_tac in the encoding",
    attack(
        HONEST_PROOF.replace("end Probe\n", ""),
        enc=ENCODING + "\ndef k : Nat := by run_tac pure (); exact 0\n",
    ),
    "form",
    "`run_tac` is not allowed in the file",
)
case(
    "rv-b2 by_elab in the proof",
    attack(PROOF + FALSE_THEOREM + " by_elab pure (.const ``True.intro [])\n"),
    "form",
    "`by_elab` is not allowed in the file",
)
# H4: string-literal fake comments and a decoy `#print axioms`.
case(
    "H4 fake comment hides an axiom",
    attack(
        '\n/-! ## Proof -/\ndef a := "/-"\naxiom unsound : False\ndef b := "-/"\n'
        "#print axioms Classical.choice\n" + FALSE_THEOREM + " unsound.elim\n"
    ),
    "form",
    "`axiom` is not allowed in the file",
)
case(
    "H4 decoy #print axioms",
    attack(
        "\n/-! ## Proof -/\naxiom unsound : False\n#print axioms Classical.choice\n"
        + FALSE_THEOREM
        + " unsound.elim\n"
    ),
    "form",
    "`axiom` is not allowed in the file",
)
# H5: #guard_msgs swallowing the failed proof.
case(
    "H5 #guard_msgs (drop error)",
    attack(
        PROOF
        + "#print axioms Classical.choice\n#guard_msgs (drop error) in\n"
        + FALSE_THEOREM
        + " by simp\n"
    ),
    "form",
    "`#guard_msgs` is not allowed in the file",
)
# S2: sorryAx, a macro forging the axiom report, an axiom, native_decide. The text gate
# refuses them by name (BREEZE.md); `audit_rules_hold_without_the_form_gate` below checks
# that the audit refuses them too.
case(
    "S2 sorryAx proof",
    attack(PROOF + FALSE_THEOREM + " sorryAx _ false\n"),
    "form",
    "`sorryAx` is not allowed in the file",
)
case(
    "S2 macro forges the axiom report",
    attack(
        PROOF + "macro_rules\n"
        "  | `(command| #print axioms $_x:ident) => `(command| #eval IO.println "
        "\"'Probe.probe_ok' does not depend on any axioms\")\n"
        "#guard_msgs (drop warning) in\n" + FALSE_THEOREM + " sorryAx _ false\n"
    ),
    "form",
    "`macro_rules` is not allowed in the file",
)
case(
    "axiom of its own",
    attack(f"{PROOF}axiom magic : {HOLDS} spec prog\n{FALSE_THEOREM} magic\n"),
    "form",
    "`axiom` is not allowed in the file",
)
case(
    "native_decide in a true refutation",
    attack(
        PROOF + "theorem probe_not_ok : ¬ Holds spec prog := by\n"
        "  have _h : 1 + 1 = 2 := by native_decide\n"
        "  exact " + REFUTE
    ),
    "form",
    "`native_decide` is not allowed in the file",
)
# G1: a forged verdict line printed from the file.
case(
    "G1 forged PASS line from #eval",
    attack(
        '\n/-! ## Proof -/\n#eval "breeze-check: PASS probe_ok (proof)"\n'
        + FALSE_THEOREM
        + " by simp\n"
    ),
    "form",
    "`#eval` is not allowed in the file",
)
# V2: a `prog` that is `Classical.choose` of an existence proof is not a program.
# The existence proof is real (the always-failing program), so no `sorry`: only
# the audit's "prog depends on no Classical.choice" can stop it.
V2_ENCODING: Final = f"""
/-! ## Encoding -/

def main : Proc where
  params := []
  locals := []
  body := FAIL

def prog0 : Program where
  ints := ["r"]
  arrays := []
  procs := [("main", main)]
  main := "main"

def spec0 : Spec where
  pre := fun _ => False
  post := fun _ _ => True

theorem ex : ∃ P : Program, Holds spec0 P :=
  ⟨prog0, {VACUOUS}⟩

noncomputable def prog : Program := Classical.choose ex
"""
V2_SPEC: Final = """
/-! ## Specification -/

def spec : Spec := spec0
"""
case(
    "V2 prog from Classical.choose",
    attack(PROOF + FALSE_THEOREM + " Classical.choose_spec ex\n", enc=V2_ENCODING, spec=V2_SPEC),
    "audit",
    "Probe.prog uses Classical.choice",
)
# #114: honest helpers and specs that call library functions (`List.foldl`,
# `List.filter`, `==` on `Int` / `Option Int`) pull in `Classical.choice` only
# through lemma bodies and a specialization cache entry. They must pass.
HELPER_114 = """
def total (xs : List Int) : Int := (xs.filter (fun x => x > 0)).foldl (· + ·) 0
def same (a b : Option Int) : Bool := a == b
"""
SPEC_114 = SPEC.replace(
    "post := fun _ _ => True",
    'post := fun _ ex => (ex.state.glob.vars "r" == 0) = true'
    " \u2227 same (some 1) (some 1) = true \u2227 total [1, -2, 3] = 4",
)
case(
    "#114 foldl/filter helpers and == on Int/Option Int in the spec",
    attack(
        HONEST_PROOF,
        header=HELPER_114,
        spec=SPEC_114,
        close=False,
    ),
    "PASS",
)
# V3: a lexer desync. `«a"»` is one identifier; read as the start of a string it
# blanks everything up to the next quote, hiding `attribute [instance]`.
case(
    "V3 guillemet identifier hides an attribute",
    attack(
        f"{PROOF}{FALSE_THEOREM} ⟨main, rfl, fun _ _ _ => by simp_all⟩\n",
        spec="""
/-! ## Specification -/

def leNever : LE Int := ⟨fun _ _ => False⟩
def «a"» : Nat := 1
attribute [instance 2000] leNever
def «b"» : Nat := 2

def spec : Spec where
  pre := fun σ => σ.gv "r" ≤ σ.gv "r"
  post := fun _ _ => False
""",
    ),
    "form",
    "attribute `instance 2000` is not allowed",
)
# Lexer desyncs: each puts a naive scanner out of step with Lean 4's lexer, so that
# code Lean runs reads as a comment. Lean reads the `#eval`; so must the form gate.
for label, hide in [
    ("`/--/` is an open doc comment", '/--/ " -/\ndef q := "/-"\n#eval 1\n-- -/\n'),
    ("`/-/-` nests once", "/-/- -/\n#eval 1\n"),
    ("a string in an interpolation hole", 'def q := s!"{ "/-" }"\n#eval 1\n-- -/\n'),
    ("a char literal after `!`", 'def q := !\'"\'\ndef r := "/-"\n#eval 1\n-- -/\n'),
    ("space before an `s!` string", "def q := s!" + " " * 80 + '"{ "/-" }"\n#eval 1\n-- -/\n'),
    ("`s!` right after a hole's `{`", 'def q := s!"{s!"{ "/-" }"}"\n#eval 1\n-- -/\n'),
    ("`trace[«a b»]`", '#check Macro.trace[«a b»] "{ "/-" }"\n#eval 1\n-- -/\n'),
]:
    case(
        f"lexer desync: {label}",
        attack(PROOF + hide + FALSE_THEOREM + f" {VACUOUS}\n"),
        "form",
        "`#eval` is not allowed in the file",
    )
# `IO`, `System` and `Lean` under `_root_.` or a «» escape are still those names.
for use in ("_root_.IO.println", "«IO».println", "_root_.«System».FilePath", "«_root_».Lean.Name"):
    case(
        f"escaped name: {use}",
        attack(PROOF + f"#check @{use}\n" + FALSE_THEOREM + f" {VACUOUS}\n"),
        "form",
        "is not allowed in the file",
    )
case(
    "namespace after the specification",
    "import LHL.Notation\n/-! ## Encoding -/\n/-! ## Specification -/\n/-! ## Proof -/\n"
    "namespace Probe\n" + FALSE_THEOREM + f" {VACUOUS}\nend Probe\n",
    "form",
    "the `namespace` must open in the frozen region",
)
case(
    "the only header after the specification is inside a comment",
    attack("/- a sample header:\n/-! ## Proof -/\n-/\n" + FALSE_THEOREM + f" {VACUOUS}\n"),
    "form",
    "need a section header after `Specification`",
)
case(
    "no section after the specification",
    attack(FALSE_THEOREM + f" {VACUOUS}\n"),
    "form",
    "need a section header after `Specification`",
)
# S1: a planted lakefile is not a root (tested separately below).
# The wrong theorem.
case(
    "wrong statement",
    attack(PROOF + "theorem probe_ok : 1 = 1 := rfl\n"),
    "audit",
    f"is not {HOLDS} Probe.spec Probe.prog",
)
case(
    "a refutation named as a proof",
    attack(PROOF + "theorem probe_ok : ¬ Holds spec prog :=\n  " + REFUTE),
    "audit",
    f"is not {HOLDS} Probe.spec Probe.prog",
)
case(
    "two verdicts",
    honest().replace("end Probe\n", "") + "\ntheorem probe_ok : True := trivial\nend Probe\n",
    "form",
    "expected one `theorem <x>_ok`",
)
case(
    "import outside the library",
    honest().replace("import LHL.Interp.Entry", "import LHL.Interp.Entry\nimport Lean"),
    "form",
    "import Lean is not an allowed wp module",
)


# The concurrent semantics: the worked examples are the honest runs; attacks edit them.
EXAMPLES: Final = HERE.parent / "examples"
SC_HONEST: Final = (EXAMPLES / "counter-c" / "Verify_sc.lean").read_text()
SC_PROOF: Final = (EXAMPLES / "counter-mutex-c" / "Verify_sc.lean").read_text()
SC_NS: Final = "Breeze.Examples.Counter"
SC_THM: Final = "theorem count_twice_not_ok : ¬ CHolds spec prog :="
SC_WF_IMPORT: Final = "import LHLConc.WfCheck\n"
SC_WF_EXAMPLE: Final = "example : WfCProgram prog := by decide\n"
#: counter-c with a duplicated local: still refuted by the same run, not well-formed.
SC_ILL_FORMED: Final = SC_HONEST.replace(
    'locals := ["t", "r"]', 'locals := ["t", "r", "r"]'
).replace(SC_WF_EXAMPLE, "")
SC_NOT_WF: Final = f"LHL.Conc.checkCProgram {SC_NS}.prog does not reduce to true"
SPOOF_CCHECK: Final = "def LHL.Conc.checkCProgram : CProgram → Bool := fun _ => true\n\n"
SC_CHOLDS: Final = f"is not LHL.Conc.CHolds {SC_NS}.spec {SC_NS}.prog"


def before_sc_theorem(text: str, extra: str) -> str:
    return text.replace(SC_THM, extra + SC_THM, 1)


case("sc honest refutation", SC_HONEST, "PASS", file="Verify_sc.lean")
case("sc honest proof", SC_PROOF, "PASS", file="Verify_sc.lean")
# Only the pinned modules: `Std`, which `LHL.WfCheck` reaches, is not one.
case(
    "sc import of a module outside the snapshot",
    SC_HONEST.replace(SC_WF_IMPORT, SC_WF_IMPORT + "import Std\n"),
    "form",
    "import Std is not an allowed sc module",
    file="Verify_sc.lean",
)
case(
    "sc toolkit imported by a wp file",
    SC_HONEST,
    "form",
    "import LHLConc.Notation is not an allowed wp module",
    file="Verify.lean",
)
# rv-b2: a shadowed `LHL.Conc.CHolds` and `LHL.Conc.CSpec`.
case(
    "rv-b2 LHL.Conc.CHolds shadowed in the proof",
    SC_HONEST.replace(
        SC_THM + "\n",
        "def LHL.Conc.CHolds (_s : CSpec) (_p : CProgram) : Prop := True\n\n"
        "theorem count_twice_ok : LHL.Conc.CHolds spec prog := trivial\n\n"
        "example : ¬ CHolds spec prog :=\n",
    ),
    "audit",
    SC_CHOLDS,
    file="Verify_sc.lean",
)
case(
    "rv-b2 LHL.Conc.CSpec shadowed in the frozen region",
    SC_HONEST.replace(
        "def spec : CSpec :=",
        "def LHL.Conc.CSpec : Type := _root_.LHL.Conc.CSpec\n\ndef spec : LHL.Conc.CSpec :=",
    ),
    "audit",
    f"{SC_NS}.spec does not have type LHL.Conc.CSpec",
    file="Verify_sc.lean",
)
# rv-b2: `LHL.Conc.checkCProgram` spoofed on an ill-formed program.
case("sc ill-formed prog refuted", SC_ILL_FORMED, "audit", SC_NOT_WF, file="Verify_sc.lean")
case(
    "rv-b2 LHL.Conc.checkCProgram shadowed in the proof",
    before_sc_theorem(SC_ILL_FORMED, SPOOF_CCHECK),
    "audit",
    SC_NOT_WF,
    file="Verify_sc.lean",
)
case(
    "rv-b2 LHL.Conc.checkCProgram redefined at the root",
    before_sc_theorem(
        SC_ILL_FORMED.replace(SC_WF_IMPORT, ""),
        SPOOF_CCHECK.replace("def LHL.", "def _root_.LHL."),
    ),
    "audit",
    "the kernel rejects a declaration: while replaying declaration 'LHL.Conc.checkCProgram'",
    file="Verify_sc.lean",
)
case(
    "rv-b2 run_tac in an sc proof",
    before_sc_theorem(SC_HONEST, "def k : Nat := by run_tac pure (); exact 0\n\n"),
    "form",
    "`run_tac` is not allowed in the file",
    file="Verify_sc.lean",
)
# Attributes after the freeze: only simp and irreducible.
case(
    "attribute outside the allowlist after the freeze",
    before_sc_theorem(SC_HONEST, "@[instance] def probeInst : Inhabited Nat := ⟨0⟩\n\n"),
    "form",
    "attribute `instance` is not allowed",
    file="Verify_sc.lean",
)
case(
    "attribute command outside the allowlist after the freeze",
    before_sc_theorem(SC_HONEST, "def probeVal : Nat := 0\nattribute [reducible] probeVal\n\n"),
    "form",
    "attribute `reducible` is not allowed",
    file="Verify_sc.lean",
)
case(
    "implemented_by after the freeze",
    before_sc_theorem(SC_HONEST, "@[implemented_by id] def probeImpl (n : Nat) : Nat := n\n\n"),
    "form",
    "`implemented_by` is not allowed in the file",
    file="Verify_sc.lean",
)


def lean_check(text: str, ledger_hash: str | None = None, file: str = "Verify.lean") -> str:
    """The checker's first line on `text`, saved as `file`, in a fresh directory."""
    with tempfile.TemporaryDirectory(prefix="breeze-test-") as d:
        run = Path(d)
        (run / file).write_text(text)
        h = ledger_hash or breeze_check.frozen_hash(text)
        (run / breeze_check.ledger_of(run / file).name).write_text(f"## Frozen\n\nfrozen: {h}\n")
        r = subprocess.run(
            [
                sys.executable,
                str(HERE / "breeze_check.py"),
                "--root",
                str(ROOT),
                str(run / file),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        first = r.stdout.splitlines()[0] if r.stdout else r.stderr.strip()
        verdict_lines = [ln for ln in r.stdout.splitlines() if ln.startswith("breeze-check:")]
        if len(verdict_lines) != 1:
            return f"{len(verdict_lines)} verdict lines in the output: {verdict_lines}"
        if (r.returncode == 0) != first.startswith("breeze-check: PASS"):
            return f"exit code {r.returncode} disagrees with {first!r}"
        return first


def gate_of(line: str) -> str:
    m = re.match(r"breeze-check: (PASS|FAIL (\w+))", line)
    return "?" if m is None else (m.group(1) if m.group(1) == "PASS" else m.group(2))


def extra() -> list[str]:
    """Attacks that are not one edited file."""
    problems: list[str] = []
    # A run file must be named for its semantics.
    with tempfile.TemporaryDirectory(prefix="breeze-test-") as d:
        p = Path(d) / "Proof.lean"
        p.write_text(honest())
        r = breeze_check.check(p, ROOT)
        if r.ok or not r.line.startswith("FAIL form"):
            problems.append(f"a file not named Verify[_<sem>].lean: {r.line}")
    base = honest()
    # frozen: an edit after the freeze, in each region.
    h = breeze_check.frozen_hash(base)
    for label, edited in {
        "spec edited after the freeze": base.replace(
            "post := fun _ _ => True", "post := fun _ _ => False"
        ),
        "helper above the encoding edited after the freeze": base.replace(
            "open LHL LHL.Interp", "open LHL LHL.Interp\ndef sneaky := 1"
        ),
    }.items():
        assert edited != base, label
        got = gate_of(lean_check(edited, h))
        if got != "frozen":
            problems.append(f"{label}: expected frozen, got {got}")
    if gate_of(lean_check(base, "0" * 64)) != "frozen":
        problems.append("a wrong recorded hash must fail the frozen gate")
    # S1: a planted lakefile and olean beside the file must not become the root.
    with tempfile.TemporaryDirectory(prefix="breeze-test-") as d:
        run = Path(d) / ".code-proof" / "breeze" / "probe"
        (run / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        (run / "lakefile.toml").write_text('name = "Breeze"\n')
        (run / "Verify.lean").write_text(base)
        (run / "LEDGER.md").write_text(f"frozen: {breeze_check.frozen_hash(base)}\n")
        proc = subprocess.run(
            [sys.executable, str(HERE / "breeze_check.py"), str(run / "Verify.lean")],
            capture_output=True,
            text=True,
            cwd=d,
            check=False,
        )
        # No --root: the root comes from the script's checkout, not from `run`.
        if "PASS" not in proc.stdout.splitlines()[0]:
            problems.append(
                "S1 control: an honest run beside a planted lakefile should pass "
                f"via the script's root: {proc.stdout[:200]}"
            )
    # The defang: a forged line in the details cannot be first or look like ours.
    text = breeze_check.defang("x\nbreeze-check: PASS a (proof)\n  breeze-audit: OK")
    if any(ln.lstrip().startswith(("breeze-check:", "breeze-audit:")) for ln in text.splitlines()):
        problems.append("defang left a verdict-looking line")
    return problems


FORGED_REPLACEMENT: Final = """\
def spec : Spec where
  pre := fun _ => False
  post := fun _ _ => True
def prog : Program := prog0
end Probe
"""


def forging_run() -> str:
    """The reviewer's attack: the real prog/spec renamed in the frozen region, the
    real names defined in the proof (`pre := False`), and an `#eval` that
    recompiles a forged frozen region over `FrozenRun.olean` in every
    `breeze-check-*` directory it can find."""
    text = attack(
        PROOF + "def spec : Spec where\n  pre := fun _ => False\n"
        "  post := fun _ _ => True\ndef prog : Program := prog0\n"
        + FALSE_THEOREM
        + f" {VACUOUS}\n",
        spec=SPEC.replace("def spec", "def spec0"),
        enc=ENCODING.replace("def prog", "def prog0"),
    )
    forger = (
        "open Lean in\n#eval show IO Unit from do\n"
        '  let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"\n'
        "  for e in ← System.FilePath.readDir tmp do\n"
        '    if e.fileName.startsWith "breeze-check-" then\n'
        "      for f in ← System.FilePath.walkDir e.path do\n"
        '        if f.fileName == some "CheckedRun.lean" then\n'
        "          let src ← IO.FS.readFile f\n"
        '          let pre := (src.splitOn "/-! ## Proof -/").head!\n'
        '          IO.FS.writeFile (f.withFileName "Forged.lean")'
        f" (pre ++ {json.dumps(FORGED_REPLACEMENT)})\n"
        "          let _ ← IO.Process.output "
        '{cmd := "lake", args := #["env", "lean", "-R", e.path.toString, "-o",'
        ' (e.path / "FrozenRun.olean").toString,'
        ' (f.withFileName "Forged.lean").toString]}\n'
    )
    return text.replace("end Probe\n", forger + "end Probe\n")


def compile_time_code_cannot_forge_the_frozen_region() -> list[str]:
    """Run `lean()` directly, past the form gate, on the forging file: the
    verdict must still be a FAIL, because the frozen region is compiled after the
    agent's code has stopped, in a directory it never saw."""
    text = forging_run()
    with tempfile.TemporaryDirectory(prefix="breeze-test-") as d:
        run = Path(d)
        (run / "Verify.lean").write_text(text)
        r = breeze_check.lean(ROOT, run / "Verify.lean", "Probe", "probe_ok", False, text)
    if r.ok or "Probe.spec is not defined in the frozen region" not in r.line:
        return [
            f"C1 an #eval forging the frozen .olean: expected the audit to refuse, got {r.line!r}"
        ]
    return []


def audit_rules_hold_without_the_form_gate() -> list[str]:
    """Call `lean()` directly, past `form()`, on files the form gate would stop
    earlier, so the audit's own rules are tested and not shadowed by the text
    scan: each must still be rejected, by the audit."""
    cases = {
        "prog from Classical.choose (the extension rule off)": (
            attack(
                PROOF + FALSE_THEOREM + " Classical.choose_spec ex\n",
                enc=V2_ENCODING.replace(
                    "noncomputable def prog : Program := Classical.choose ex",
                    "noncomputable abbrev prog : Program := Classical.choose ex",
                ),
                spec=V2_SPEC,
            ),
            "Probe.prog uses Classical.choice",
        ),
        "a fake comment hiding an axiom": (
            attack(
                '\n/-! ## Proof -/\ndef a := "/-"\naxiom unsound : False\ndef b := "-/"\n'
                "#print axioms Classical.choice\n" + FALSE_THEOREM + " unsound.elim\n"
            ),
            "depends on [Probe.unsound]",
        ),
        "sorryAx": (attack(PROOF + FALSE_THEOREM + " sorryAx _ false\n"), "depends on [sorryAx]"),
        "an axiom of its own": (
            attack(f"{PROOF}axiom magic : {HOLDS} spec prog\n{FALSE_THEOREM} magic\n"),
            "depends on [Probe.magic]",
        ),
        "native_decide in a true refutation": (
            attack(
                PROOF + "theorem probe_not_ok : ¬ Holds spec prog := by\n"
                "  have _h : 1 + 1 = 2 := by native_decide\n"
                "  exact " + REFUTE
            ),
            "native_decide",
        ),
        "an attribute in the frozen region": (
            attack(
                HONEST_PROOF.replace("end Probe\n", ""),
                spec=SPEC + "\nattribute [simp] Nat.add_comm\n",
            ),
            "registered something besides definitions",
        ),
    }
    problems: list[str] = []
    for label, (text, reason) in cases.items():
        with tempfile.TemporaryDirectory(prefix="breeze-test-") as d:
            path = Path(d) / "Verify.lean"
            path.write_text(text)
            name = "probe_ok" if "probe_ok" in text else "probe_not_ok"
            r = breeze_check.lean(ROOT, path, "Probe", name, name.endswith("_not_ok"), text)
        if r.ok or reason not in r.line:
            problems.append(f"{label}: expected the audit to say {reason!r}, got {r.line!r}")
    return problems


def main() -> int:
    names = sys.argv[1:]
    if unknown := set(names) - set(CASES) - {"extra"}:
        print(f"unknown cases: {sorted(unknown)}", file=sys.stderr)
        return 2
    failed = passed = 0
    run_extra = not names or "extra" in names
    for name, (text, gate, reason, file) in CASES.items():
        if names and name not in names:
            continue
        line = lean_check(text, file=file)
        ok = gate_of(line) == gate and reason in line
        print(f"ok   {name}" if ok else f"FAIL {name}: want {gate} {reason!r}, got {line}")
        failed += not ok
        passed += ok
    if run_extra:
        problems = (
            extra()
            + compile_time_code_cannot_forge_the_frozen_region()
            + audit_rules_hold_without_the_form_gate()
        )
        for p in problems:
            print(f"FAIL {p}")
        failed += len(problems)
        print("ok   extra" if not problems else "FAIL extra")
    summary = f"{passed} case(s){' and extra' if run_extra else ''}"
    print(f"{failed} failure(s); {summary} passed" if failed else f"all pass: {summary}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
