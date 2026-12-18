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

# The merge gates. `ci/check.sh [--full] [<Lang>...]`; no language means all.
# --full adds the slow gates (mutation testing).
# Corpora are read from $LEANSEM_CORPORA (default corpora/fetched) and results are
# cached in $LEANSEM_RESULTS (default .cache/results; see tools/README.md).
# $LEANSEM_SHARD=I/N (CI) runs the I-th of N slices of the program lists
# (tools/shard.py, which accepts only the canonical I/N); the whole-repository
# checks run in every shard. The N shards together run exactly what an unsharded run does.
set -euo pipefail
cd "$(dirname "$0")/.."
full=0
if [[ "${1:-}" == --full ]]; then full=1; shift; fi
export LEANSEM_CORPORA=${LEANSEM_CORPORA:-$PWD/corpora/fetched}
export LEANSEM_RESULTS=${LEANSEM_RESULTS:-$PWD/.cache/results}
langs=("$@")
shard=${LEANSEM_SHARD:-1/1}
python3 tools/shard.py "$shard" > /dev/null
if [[ $full == 1 && $shard != 1/1 ]]; then
  echo "ci/check.sh: --full needs the whole corpus (mutation testing); LEANSEM_SHARD=$shard" >&2; exit 1
fi
first_shard=0
[[ ${shard%%/*} == 1 ]] && first_shard=1
# `shard_into VAR PATH...`: VAR, an array, is the shard's part of the paths, in
# sorted order (tools/shard.py). An empty part fails: a run that tests nothing
# must not pass.
shard_into() {
  local -n into=$1; shift
  mapfile -t into < <(python3 tools/shard.py "$shard" "$@")
  [[ ${#into[@]} -gt 0 ]] || fail "shard $shard of $# programs is empty"
}
# Languages/_template and other `_` names are not languages.
[[ ${#langs[@]} -gt 0 ]] || langs=($(ls Languages | grep -v '^_'))
jobs=$(( $(nproc) < 16 ? $(nproc) : 16 ))
tmp=
_bg_pid=
_cleanup() {
  local rc=$?
  set +e +u
  local pids=()
  [[ -n "${_bg_pid:-}" ]] && pids+=("$_bg_pid")
  local jp
  for jp in $(jobs -pr 2>/dev/null); do
    pids+=("$jp")
  done
  if [[ -n "$tmp" && -f "$tmp/unit-runner.pid" ]]; then
    local rp
    rp=$(<"$tmp/unit-runner.pid")
    [[ -n "$rp" ]] && pids+=("$rp")
  fi
  if (( ${#pids[@]} > 0 )); then
    local p
    for p in "${pids[@]}"; do
      kill -TERM "$p" 2>/dev/null
    done
    local tries=0 alive=1
    while (( alive && tries < 140 )); do
      jobs >/dev/null 2>&1 || true
      alive=0
      for p in "${pids[@]}"; do
        if kill -0 "$p" 2>/dev/null; then
          alive=1
          break
        fi
      done
      (( alive )) || break
      sleep 0.05
      tries=$(( tries + 1 ))
    done
    if (( alive )); then
      for p in "${pids[@]}"; do
        kill -KILL "$p" 2>/dev/null
      done
    fi
    wait 2>/dev/null
  fi
  # Defense-in-depth: if the unit-test coordinator died abruptly (e.g. SIGKILL),
  # stop and wait for any worker process groups it left recorded before removing $tmp.
  if [[ -n "$tmp" && -d "$tmp/cxx-units" ]]; then
    local pgf pgid pgids=()
    for pgf in "$tmp/cxx-units"/*.pgid; do
      [[ -f "$pgf" ]] || continue
      pgid=$(<"$pgf")
      [[ "$pgid" =~ ^[0-9]+$ ]] && pgids+=("$pgid")
    done
    if (( ${#pgids[@]} > 0 )); then
      for pgid in "${pgids[@]}"; do
        kill -TERM -- "-$pgid" 2>/dev/null
      done
      local gtries=0 galive=1
      while (( galive && gtries < 40 )); do
        galive=0
        for pgid in "${pgids[@]}"; do
          if kill -0 -- "-$pgid" 2>/dev/null; then
            galive=1
            break
          fi
        done
        (( galive )) || break
        sleep 0.05
        gtries=$(( gtries + 1 ))
      done
      if (( galive )); then
        for pgid in "${pgids[@]}"; do
          kill -KILL -- "-$pgid" 2>/dev/null
        done
        local ktries=0
        while (( ktries < 100 )); do
          galive=0
          for pgid in "${pgids[@]}"; do
            if kill -0 -- "-$pgid" 2>/dev/null; then
              galive=1
              break
            fi
          done
          (( galive )) || break
          sleep 0.05
          ktries=$(( ktries + 1 ))
        done
      fi
    fi
  fi
  [[ -n "$tmp" ]] && rm -rf "$tmp"
  exit "$rc"
}
for sig in 1 2 3 13 15; do eval "trap 'exit $((sig + 128))' $sig"; done
trap _cleanup EXIT
tmp=$(mktemp -d) || exit 1
_step_t=0
_step_name=
_step_done() {
  if [[ -n "$_step_name" ]]; then
    printf '  (%ds elapsed, total %ds)\n' "$(( SECONDS - _step_t ))" "$SECONDS"
  fi
}
step() {
  _step_done
  _step_name="$*"
  _step_t=$SECONDS
  printf '\n== %s\n' "$*"
}
fail() { printf 'ci/check.sh: FAIL: %s\n' "$*" >&2; exit 1; }
# Verdict counts of a driver's JSON lines.
verdicts() { python3 -c 'import json,sys,collections; print(dict(collections.Counter(json.loads(l)["verdict"] for l in open(sys.argv[1]) if "verdict" in l)))' "$1"; }
# A program the oracle discards for another reason than undefined behaviour that the
# semantics finds too (UBSan, MemorySanitizer, a libstdc++ assertion, an uninitialised read
# UBSan cannot see) was not compared: one that does not compile, times out or disagrees
# between -O0 and -O2 is evidence that silently did not run, so it fails.
unexpected_discards() { python3 -c '
import json, sys
ub = ("ubsan", "msan", "libstdc++ assertion", "uninitialised read (UBSan blind)")
bad = [l for l in open(sys.argv[1]) if (r := json.loads(l))["verdict"] == "discarded" and r.get("why") not in ub]
sys.stdout.write("".join(bad))
sys.exit(1 if bad else 0)' "$1"; }

step "no sorry, axiom, opaque or native_decide"
if grep -rnE '\b(sorry|axiom|opaque|native_decide)\b' --include='*.lean' --exclude-dir=.lake . 2>/dev/null; then
  echo "ci/check.sh: forbidden construct" >&2; exit 1
fi
step "every Lean file is a module (AGENTS.md, Lean modules)"
python3 tools/module_check_test.py || fail "module check tests"
nonmodule=$(python3 tools/module_check.py) || fail "not a module (the header does not start with \`module\`): $nonmodule"
step "lake build"
lake build
step "axioms: every theorem and definition rests on Lean's standard axioms only"
{
  find Core Proofs Languages/*/Lib Languages/*/Semantics Languages/*/Proofs -name '*.lean' |
    sed 's|^Languages/||; s|\.lean$||; s|/|.|g; s|^|import |' | sort
  cat <<'LEAN'

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let roots : List Name := [`Core, `Proofs, `Rust, `Python, `CSharp, `JavaScript, `TypeScript, `Go, `Java, `Kotlin, `Swift, `Hack, `Erlang, `OCaml, `C, `Cpp, `Ptx]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless roots.contains mod.getRoot do continue
    for c in data.constNames do
      let some ci := env.find? c | continue
      unless ci matches .thmInfo _ || ci matches .defnInfo _ do continue
      checked := checked + 1
      let extra := (← collectAxioms c).filter (fun a => !allowed.contains a)
      unless extra.isEmpty do
        bad := bad + 1
        IO.println s!"NONSTANDARD {c} ({mod}): {extra}"
  IO.println s!"axioms: {checked} theorems and definitions checked, {bad} on non-standard axioms"
  if bad > 0 then throwError "a theorem or definition rests on a non-standard axiom"
LEAN
} > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean"
step "Core: unit tests"
lake build CoreTests
step "tools: unit tests of the shared conformance driver (tools/langdriver_test.py)"
python3 tools/langdriver_test.py
step "tools: CI sharding partitions the program lists (tools/shard_test.py)"
python3 tools/shard_test.py
step "tools: parallel unit test runner stops and waits for worker process groups on cancellation (tools/run_unit_tests_test.py)"
python3 tools/run_unit_tests_test.py

rust_gates() {
  step "Rust: unit tests"
  lake build RustTests
  step "Rust: conformance: no rustc corpus or differential driver yet (rs2lhl output is tested only by its users)"
}

# The gates of a language on the shared conformance infrastructure
# (tools/README.md, "Adding a language"). Per language, at fixed paths under
# Languages/<L>/Conformance/: oracle/hooks.py (the plug-in, read by
# tools/langdriver.py and tools/langmutate.py), handwritten/ and reject/ (all
# required); optional, each skipped with a named step when absent: mutants.py,
# features_test.py (exit 0: classification complete, rejections reasoned),
# generators/gen.py (--seed --count --out, a fifth held out), suite.py (the trusted
# suite: --run-oracle --jobs N, verdict JSON lines). Runs: unit tests, the oracle smoke
# test, the features test, handwritten and rejection programs, the generated dev
# corpus, the trusted suite, and with --full the mutation run.
lang_gates() {
  local L=$1 conf=Languages/$1/Conformance
  local ext unit_targets gen_dev oracle_desc
  eval "$(python3 tools/langdriver.py --lang "$L" --shell)"
  # Required: oracle/hooks.py, handwritten/ and reject/ with programs. Optional
  # (a first slice may lack them; each absence is a named step): features_test.py,
  # generators/gen.py, mutants.py, suite.py.
  local hw=() rej=()
  shopt -s nullglob
  hw=($conf/handwritten/*$ext)
  rej=($conf/reject/*$ext)
  shopt -u nullglob
  [[ ${#hw[@]} -gt 0 ]] || fail "$L: no handwritten programs ($conf/handwritten/*$ext)"
  [[ ${#rej[@]} -gt 0 ]] || fail "$L: no rejection programs ($conf/reject/*$ext)"
  step "$L: unit tests"
  lake build "${unit_targets[@]}"
  step "$L: oracle smoke test ($oracle_desc)"
  python3 tools/langdriver.py --lang "$L" --smoke || fail "$L oracle"
  if [[ -f $conf/features_test.py ]]; then
    step "$L: frontend: every node kind classified (FEATURES.md), every rejection program rejected for its reason"
    python3 $conf/features_test.py || fail "$L features test"
  else
    step "$L: features test: SKIPPED, $conf/features_test.py absent (rejection programs still run below)"
  fi
  step "$L: difftest: handwritten programs agree with the oracle"
  python3 tools/langdriver.py --lang "$L" --jobs "$jobs" "${hw[@]}" "${rej[@]}" > "$tmp/$L-hw.jsonl" \
    || { grep -vE '"verdict": "(agree|reject-ok)"' "$tmp/$L-hw.jsonl"; fail "$L handwritten difftest"; }
  verdicts "$tmp/$L-hw.jsonl"
  local gen=() g seed count
  if [[ -f $conf/generators/gen.py ]]; then
    step "$L: difftest: generated dev corpus (generators/gen.py seeds ${gen_dev[*]%%:*}; held-out fifths not run)"
    for g in "${gen_dev[@]}"; do
      IFS=: read -r seed count <<< "$g"
      python3 $conf/generators/gen.py --seed "$seed" --count "$count" --out "$tmp/$L-gen/$seed" > /dev/null
    done
    shopt -s nullglob
    gen=("$tmp/$L-gen"/*/*$ext)
    shopt -u nullglob
    [[ ${#gen[@]} -gt 0 ]] || fail "$L: generators/gen.py wrote no programs"
    python3 tools/langdriver.py --lang "$L" --jobs "$jobs" "${gen[@]}" > "$tmp/$L-gen.jsonl" \
      || { grep -vE '"verdict": "(agree|discarded)"' "$tmp/$L-gen.jsonl"; fail "$L generated difftest"; }
    verdicts "$tmp/$L-gen.jsonl"
  else
    step "$L: generated corpus: SKIPPED, $conf/generators/gen.py absent"
  fi
  if [[ -f $conf/suite.py ]]; then
    step "$L: trusted suite ($conf/suite.py): the oracle passes it, its extracted programs agree"
    python3 $conf/suite.py --run-oracle --jobs "$jobs" > "$tmp/$L-suite.jsonl" \
      || { grep -vE '"verdict": "agree"' "$tmp/$L-suite.jsonl"; fail "$L trusted suite"; }
    grep '"layer"' "$tmp/$L-suite.jsonl" || true
    verdicts "$tmp/$L-suite.jsonl"
  else
    step "$L: trusted suite: SKIPPED, $conf/suite.py absent"
  fi
  if [[ -f $conf/byteorder/driver.py ]]; then
    step "$L: byte order: --byte-order big agrees with the pinned compiler for the big-endian target ($conf/byteorder)"
    python3 $conf/byteorder/driver.py > "$tmp/$L-bo.jsonl" \
      || { grep -vE '"verdict": "(agree|reject-ok)"' "$tmp/$L-bo.jsonl"; fail "$L byte order"; }
    verdicts "$tmp/$L-bo.jsonl"
  fi
  if [[ $full == 1 ]]; then
    if [[ -f $conf/mutants.py ]]; then
      step "$L: mutation testing: every mutant of the semantics and frontend is killed"
      python3 tools/langmutate.py --lang "$L" --jobs "$jobs" "${hw[@]}" "${rej[@]}" "${gen[@]}"
    else
      step "$L: mutation testing: SKIPPED, $conf/mutants.py absent"
    fi
  fi
}

python_gates() {
  step "Python: frontend: --report-all lists every rejection with its line and JSON summary (tools/pyreport_test.py)"
  python3 tools/pyreport_test.py || fail "Python report-all test"
  lang_gates Python
}

# PTX's oracle is a GPU (Languages/Ptx/oracle.toml), which CI does not have: the
# difftest against recorded GPU results runs where the GPU is (Languages/Ptx/README.md).
# Here: the unit tests, the frontend's rejections, and every handwritten program
# translating and running in the interpreter.
ptx_gates() {
  local conf=Languages/Ptx/Conformance
  step "Ptx: unit tests"
  lake build PtxTests
  step "Ptx: frontend rejections and the baseline translation ($conf/features_test.py)"
  python3 $conf/features_test.py
  step "Ptx: every handwritten program translates and runs in the interpreter (no GPU results)"
  python3 $conf/difftest.py
  if [[ $full == 1 ]]; then
    step "Ptx: mutation testing: every mutant of the semantics and frontend is killed"
    python3 $conf/mutate.py --jobs "$jobs"
  fi
}

for l in "${langs[@]}"; do
  case $l in
    Rust) rust_gates ;;
    Python) python_gates ;;
    Ptx) ptx_gates ;;
    *) if [[ -f Languages/$l/Conformance/oracle/hooks.py ]]; then lang_gates "$l"; else fail "no gates for $l"; fi ;;
  esac
done
_step_done
echo "ci/check.sh: all steps passed (${SECONDS}s)"
