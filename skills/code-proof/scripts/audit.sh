#!/usr/bin/env bash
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

# Proof hygiene for a Lake project: no sorry/admit/axiom/opaque/native_decide in the sources
# (outside the owner's pinned challenge, whose statements are sorry by design), then
# #print axioms on named theorems must show only Lean's three.
# Usage: audit.sh PROJECT_DIR MODULE THEOREM...
#   MODULE   the project module that declares the theorems, e.g. ProofsLib.Queue (a module of
#            this project, not of the semantics package)
#   THEOREM  fully qualified names, e.g. Proj.enqueue_correct
# Exit 0 only on AUDIT OK. This is a fast local check; comparator (pin-check.sh) is the gate.
# Not a sandbox: `lake build` runs the project's #eval/run_cmd/macros as you, and a hostile
# project can forge any in-process check. The scan rejects the known forging routes
# (redefining commands, elaboration-time IO); comparator's sandboxed replay is the real defence.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mg="$here/memguard.sh" # heavy steps share the machine's slots
proj="${1:?usage: audit.sh PROJECT_DIR MODULE THEOREM...}"
mod="${2:?module}"
shift 2
[[ $# -gt 0 ]] || {
  echo "audit.sh: name at least one theorem"
  exit 2
}
cd "$proj" || {
  echo "AUDIT FAILED (no project at $proj)"
  exit 2
}
# 1. Source scan, outside comments (line, block and doc comments are blanked by lean_scan.py,
#    so a doc comment that names `axiom` is not a hit; strings still count).
forbidden='\b(sorry|sorryAx|admit|axiom|opaque|native_decide|macro_rules|elab_rules|run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b|\+native|implemented_by|@\[extern|#print'
reasons=()
if hits=$(python3 "$here/lean_scan.py" "$forbidden" . --exclude ./pinned/Pinned/Challenge.lean --exclude ./semantics); then :; else
  if [[ -z "$hits" ]]; then
    echo "AUDIT FAILED (lean_scan.py did not run)"
    exit 2
  fi
  echo "$hits" | sed 's/^/FORBIDDEN  /'
  reasons+=("$(wc -l <<<"$hits" | tr -d ' ') forbidden construct(s) in the sources, first: $(head -1 <<<"$hits" | sed 's/  |.*//')")
fi

# 2. #print axioms, one theorem per probe file so each output is unambiguous; Lean wraps long
#    axiom lists over several lines, so the whole output is read, not one line.
if ! b=$("$mg" lake build "$mod" 2>&1); then
  echo "$b" | tail -20
  echo "AUDIT FAILED (lake build $mod): $(grep -m1 -E '(^|: )error' <<<"$b" || echo "see the lines above")"
  exit 1
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for t in "$@"; do
  printf 'import %s\n#print axioms %s\n' "$mod" "$t" >"$tmp/Audit.lean"
  # The lean binary ignores LEAN_NUM_THREADS (memguard sets it for Lake); -j bounds it.
  # shellcheck disable=SC2016 # expanded by the inner sh, inside memguard
  if ! out=$("$mg" sh -c 'exec lake env lean -j "$MEMGUARD_THREADS" "$1"' sh "$tmp/Audit.lean" 2>&1); then
    echo "$out" | head -5 | sed 's/^/          /'
    echo "MISSING  $t"
    reasons+=("$t: not found or did not elaborate (see the indented lines above)")
    continue
  fi
  flat=$(tr '\n' ' ' <<<"$out")
  if grep -q 'does not depend on any axioms' <<<"$flat"; then
    echo "CHECKED  $t"
    continue
  fi
  list=$(sed -nE 's/.*depends on axioms: \[([^]]*)\].*/\1/p' <<<"$flat")
  if [[ -z "$list" ]]; then
    echo "$out" | head -5 | sed 's/^/          /'
    echo "UNPARSED $t"
    reasons+=("$t: #print axioms output not understood")
    continue
  fi
  extra=$(tr ',' '\n' <<<"$list" | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound' | grep -v '^$' || true)
  if [[ -n "$extra" ]]; then
    echo "NONSTD   $t: $(tr '\n' ' ' <<<"$extra")"
    reasons+=("$t: depends on $(tr '\n' ' ' <<<"$extra" | sed 's/ $//')")
  else echo "CHECKED  $t"; fi
done
if [[ ${#reasons[@]} == 0 ]]; then echo "AUDIT OK"; else
  echo "AUDIT FAILED: ${#reasons[@]} reason(s)"
  printf '  - %s\n' "${reasons[@]}"
  exit 4
fi
