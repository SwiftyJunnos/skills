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

# Preflight for the code-proof skill, lane-aware.
# Usage: preflight.sh [--lane breeze|flight|cert] [--semantics wp,sc] [PATH...]
#   The lane comes from --lane, else $CODE_PROOF_LANE (or the older $ANTONY_LANE), else none
#   (common checks only, run before the fork picks a lane; exit 0 prints "COMMON OK").
#   PATH: source files or directories under check (flight and cert: required; their languages are reported).
#   --semantics (breeze only): the semantics the run picked; builds their Lean libraries in
#   breeze/lean (sc: BreezeSc; about a minute cold, seconds after).
# No lane or breeze: python3 (3.11+) runs the Breeze checker's --help (offline, no downloads).
# Shared Lean checks (every lane): elan, lake and lean;
#   breeze/lean/lean-toolchain equal to semantics/lean-toolchain; `lake build` in breeze/lean
#   (seconds; deliberately not through memguard).
# Flight only: the semantics and its toolchain, each language ready, lacking or missing, network,
#   pin tools, disk, memguard. In the breeze lane a missing or lacking semantics, or a lacking or missing
#   language among the PATHs, is a NOTE, never a STOP. Lacking and missing languages are WARNs in flight: the skill builds
#   them (flight/FLIGHT.md step 4, references/new-language.md).
# Prints one line per check: OK, NOTE, WARN or STOP. Exit 0 only when no STOP was printed;
# exit 3 on any STOP, exit 2 on bad usage. A STOP ends the agent's loop until the human responds.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck source=../config.env
source "$here/config.env"
# shellcheck source=cxx-lang.sh
source "$here/scripts/cxx-lang.sh"

lane="${CODE_PROOF_LANE:-${ANTONY_LANE:-}}" # ANTONY_*: the names before the rename
if [[ "${1:-}" == --lane ]]; then
  if [[ $# -lt 2 ]]; then
    echo "usage: preflight.sh [--lane breeze|flight|cert] [PATH...]   (--lane needs a value)"
    exit 2
  fi
  lane="$2"
  shift 2
fi
semantics="wp"
if [[ "${1:-}" == --semantics ]]; then
  if [[ $# -lt 2 || $lane != breeze ]]; then
    echo "usage: preflight.sh --lane breeze --semantics wp,sc [PATH...]   (--semantics is breeze only, and needs a value)"
    exit 2
  fi
  semantics="$2"
  shift 2
  for sem in ${semantics//,/ }; do
    case $sem in
      wp | sc) ;;
      *)
        echo "usage: preflight.sh --lane breeze --semantics wp,sc   ($sem is not wp or sc; rc11 is no longer supported)"
        exit 2
        ;;
    esac
  done
fi
case "$lane" in
  "" | breeze | flight | cert) ;;
  *)
    echo "usage: preflight.sh [--lane breeze|flight|cert] [PATH...]   (lane: $lane is not breeze, flight or cert)"
    exit 2
    ;;
esac
if [[ ("$lane" == flight || "$lane" == cert) && $# -eq 0 ]]; then
  echo "usage: preflight.sh --lane $lane PATH..."
  exit 2
fi

stops=0
ok() { echo "OK    $*"; }
warn() { echo "WARN  $*"; }
note() { echo "NOTE  $*"; }
stop() {
  echo "STOP  $*"
  stops=$((stops + 1))
}

# Invalid resource overrides must fail before any compilation, network or guard child.
if [[ -n "$MEMGUARD_BUDGET_ERROR" ]]; then
  stop "memory guard: $MEMGUARD_BUDGET_ERROR"
  echo "PREFLIGHT: $stops STOP(s). Report them to the human and wait."
  exit 3
fi

# --- Breeze launcher (before any Lean build in common/breeze preflight) --------------------
# Flight and cert do not use the checker, but still run the shared Lean checks below.
# Exercise the documented executable with python3 (3.11+, standard library only).
# --help reads no candidate and runs no Lean; nothing is installed or downloaded.
if [[ -z "$lane" || "$lane" == breeze ]]; then
  if ! command -v python3 >/dev/null; then
    stop "breeze checker launcher: python3 missing (not on PATH). Provide python3 3.11 or newer, then run '$here/breeze/bin/breeze_check.py --help' and preflight again. Nothing is installed or downloaded by this check."
  elif ! launcher_out=$(python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 11) else 1)' 2>&1); then
    stop "breeze checker launcher: python3 is older than 3.11 or unusable (3.11 or newer required). Provide a compatible python3 and run preflight again. Nothing is installed or downloaded by this check:
$(tail -15 <<<"$launcher_out" | sed 's/^/        /')"
  elif launcher_out=$(python3 "$here/breeze/bin/breeze_check.py" --help 2>&1); then
    ok "breeze checker launcher: python3 usable (offline --help)"
  else
    stop "breeze checker launcher: python3 could not run the checker (3.11 or newer required). Provide a compatible python3, then run '$here/breeze/bin/breeze_check.py --help' and preflight again. Nothing is installed or downloaded by this check:
$(tail -15 <<<"$launcher_out" | sed 's/^/        /')"
  fi
  if [[ $stops -gt 0 ]]; then
    echo
    echo "PREFLIGHT: $stops STOP(s). Report them to the human and wait."
    exit 3
  fi
fi

# --- Lean ---------------------------------------------------------------------------------
# config.env puts elan's bin directory on PATH when lake is not on it (non-login shells over
# ssh or a remote runner do not read the profile that does); say so, so a later failure is not a mystery.
[[ -n "${ELAN_PATH_ADDED:-}" ]] && ok "PATH: lake was not on PATH; added $ELAN_PATH_ADDED (config.env)"
tools="elan lake lean"
for tool in $tools; do
  if command -v "$tool" >/dev/null; then
    ok "$tool: $(command -v "$tool")"
  else stop "$tool missing (not on PATH, nor in ${ELAN_HOME:-$HOME/.elan}/bin). Install elan (https://github.com/leanprover/elan); it provides lake and lean. Do not replace a Lean check with reasoning."; fi
done

# --- Common: breeze/lean and its toolchain --------------------------------
BREEZE_LEAN="$here/breeze/lean"
if [[ -f "$BREEZE_LEAN/lean-toolchain" ]]; then
  bt=$(cat "$BREEZE_LEAN/lean-toolchain")
  if [[ -f "$LEANSEM_DIR/lean-toolchain" ]]; then
    if [[ "$bt" == "$(cat "$LEANSEM_DIR/lean-toolchain")" ]]; then
      ok "toolchain: breeze/lean and semantics agree ($bt)"
    else stop "toolchain mismatch: breeze/lean wants $bt, semantics wants $(cat "$LEANSEM_DIR/lean-toolchain"): breeze and flight run on one Lean (the semantics')"; fi
  else
    note "semantics toolchain not readable at $LEANSEM_DIR/lean-toolchain: breeze/lean's ($bt) is used unchecked"
  fi
  if [[ $stops -eq 0 ]] && command -v lake >/dev/null; then
    if build_out=$(cd "$BREEZE_LEAN" && lake build 2>&1); then
      ok "lake build in breeze/lean"
    else stop "lake build failed in $BREEZE_LEAN (not run through memguard; seconds when it works):
$(tail -15 <<<"$build_out" | sed 's/^/        /')"; fi
  fi
else stop "breeze/lean/lean-toolchain missing at $BREEZE_LEAN: the breeze package is not in this checkout"; fi
# A self-contained copy (the open-source skill) records what it was built from.
if [[ -f "$here/PINS.toml" ]]; then
  pin() { awk -v s="[$1]" -v k="$2" '$1 == s { on = 1; next } /^\[/ { on = 0 } on && $1 == k { gsub(/"/, "", $3); print $3 }' "$here/PINS.toml"; }
  note "built from: skill $(pin skill commit | cut -c1-12), semantics $(pin semantics source_commit | cut -c1-12), proofcert $(pin proofcert source_commit | cut -c1-12) (PINS.toml)"
fi
if [[ -z "$lane" ]]; then
  echo
  if [[ $stops -gt 0 ]]; then
    echo "PREFLIGHT: $stops STOP(s). Report them to the human and wait."
    exit 3
  fi
  echo "COMMON OK: pick the lane (SKILL.md, Start: common preflight, then choose a lane), then run again with --lane breeze|flight|cert"
  exit 0
fi

# --- Target checkout: git, hg or sl -------------------------------------------------------
in_vcs_checkout() {
  local dir
  if [[ -d "$1" ]]; then dir="$1"; else dir=$(dirname "$1"); fi
  dir=$(cd "$dir" 2>/dev/null && pwd -P) || return 1
  while true; do
    [[ -e "$dir/.git" || -d "$dir/.hg" || -d "$dir/.sl" ]] && return 0
    [[ "$dir" == / ]] && return 1
    dir=$(dirname "$dir")
  done
}
if [[ $# -gt 0 ]]; then
  non_vcs=()
  for p in "$@"; do
    [[ -e "$p" ]] || continue
    in_vcs_checkout "$p" || non_vcs+=("$p")
  done
  if [[ ${#non_vcs[@]} -gt 0 ]]; then
    warn "not in a git/hg/sl checkout (${non_vcs[0]}): commits, .git/info/exclude and per-day rebases are skipped; identify originals by sha256"
  fi
fi

# Free space where the work happens (the working directory) and where scratch goes (TMPDIR).
disk_check() {
  local dir free_gb seen=" "
  for dir in "$PWD" "${TMPDIR:-/tmp}"; do
    [[ "$seen" == *" $dir "* ]] && continue
    seen="$seen$dir "
    free_gb=$(df -Pk "$dir" | awk 'NR==2 {print int($4 / 1048576)}')
    if [[ "$free_gb" -ge "$DISK_MIN_FREE_GB" ]]; then
      ok "disk: ${free_gb} GB free in $dir"
    else warn "disk: ${free_gb} GB free in $dir, below ${DISK_MIN_FREE_GB} GB (mathlib cache plus .lake)"; fi
  done
}

# --- Cert lane: Linux x86_64, C only, proofcert checkout, one toolchain -------------------
if [[ "$lane" == cert ]]; then
  if [[ $(uname -s) == Linux && $(uname -m) == x86_64 ]]; then
    ok "platform: Linux x86_64"
  else
    stop "the cert lane runs on Linux x86_64 only ($(uname -s) $(uname -m) here); use the flight lane (C is ready there)"
  fi
  if [[ -f "$PROOFCERT_DIR/verifier/lakefile.toml" ]]; then
    pc_rev=$(git -C "$PROOFCERT_DIR" rev-parse --short HEAD 2>/dev/null ||
      awk '{ print $1 }' "$PROOFCERT_DIR/VERSION" 2>/dev/null || echo "?")
    ok "proofcert: $PROOFCERT_DIR at $pc_rev"
    pc_tc=$(cat "$PROOFCERT_DIR/verifier/lean-toolchain" 2>/dev/null || true)
    if [[ -z "$pc_tc" ]]; then
      stop "proofcert has no verifier/lean-toolchain at $PROOFCERT_DIR"
    elif [[ -n "${bt:-}" && "$pc_tc" != "$bt" ]]; then
      stop "toolchain mismatch: proofcert wants $pc_tc, breeze/lean wants $bt (one Lean across lanes)"
    else
      ok "toolchain: proofcert matches ($pc_tc)"
    fi
    crate="$PROOFCERT_DIR/compcert-port/tools/csyntax2sexp-rs"
    exporter="$crate/target/release/csyntax2sexp-rs"
    fresh_exporter() { # built and newer than its sources: csem-extract.sh uses it as is
      [[ -x $exporter ]] || return 1
      local f
      for f in "$crate/Cargo.toml" "$crate"/src/*.rs; do [[ ! $f -nt $exporter ]] || return 1; done
    }
    if [[ $LHL_TRACK == elan && -f "$crate/src/main.rs" ]]; then
      # The open-source skill builds the std-only extractor with rustc alone (no Cargo needed).
      command -v gcc >/dev/null || stop "gcc missing: the cert lane's C extractor runs gcc -E (install gcc)"
      if fresh_exporter; then
        ok "extractor: $exporter"
      elif ! command -v rustc >/dev/null; then
        stop "rustc missing: the cert lane builds its C extractor with it (install Rust: https://rustup.rs)"
      elif mkdir -p "$crate/target/release" &&
        build_out=$(rustc --edition 2021 -C opt-level=3 --crate-name csyntax2sexp_rs \
          -o "$exporter" "$crate/src/main.rs" 2>&1); then
        ok "extractor: built $exporter with $(rustc --version)"
      else
        stop "rustc could not build the C extractor in $crate:
$(tail -15 <<<"$build_out" | sed 's/^/        /')"
      fi
    elif [[ -x "$PROOFCERT_DIR/verifier/tools/csem-extract.sh" ]] && command -v gcc >/dev/null &&
      { [[ -n "${CSYNTAX2SEXP_LGPL:-}" && -x "$CSYNTAX2SEXP_LGPL" ]] || fresh_exporter ||
        command -v cargo >/dev/null; }; then
      ok "extractor: csem-extract.sh available (csyntax2sexp-rs)"
    else
      note "no C extractor available here; only committed extractions can be proved"
    fi
  else
    if [[ $LHL_TRACK == elan ]]; then
      msg="proofcert not found at $PROOFCERT_DIR: run install.sh --proofcert DIR (or use the flight lane)"
      stop "$msg"
    else
      stop "cert lane is not installed on this track yet; use the flight lane (C is ready there)"
    fi
  fi
  c_count=0 non_c=()
  cert_prune=(-not -path '*/.git/*' -not -path '*/.lake/*')
  for d in $SOURCE_EXCLUDE_DIRS; do cert_prune+=(-not -path "*/$d/*"); done
  for p in "$@"; do
    [[ -e "$p" ]] || {
      stop "path does not exist: $p"
      continue
    }
    while IFS= read -r f; do
      case "$f" in
        *.c | *.h) c_count=$((c_count + 1)) ;;
        *.cc | *.cpp | *.cxx | *.hh | *.hpp | *.rs | *.py | *.go | *.java | *.kt | *.js | *.ts | *.swift | *.cs | *.ml | *.erl | *.php | *.hack)
          non_c+=("$f")
          ;;
      esac
    done < <(find "$p" -type f "${cert_prune[@]}" 2>/dev/null)
  done
  if [[ ${#non_c[@]} -gt 0 ]]; then
    stop "the cert lane is C only (found non-C source, e.g. ${non_c[0]}); use the flight or breeze lane"
  elif [[ $c_count -eq 0 ]]; then
    stop "no C source files (.c/.h) found in: $*"
  else
    ok "target: $c_count C source/header file(s)"
  fi
  disk_check
  echo
  if [[ $stops -gt 0 ]]; then
    echo "PREFLIGHT: $stops STOP(s). Report them to the human and wait."
    exit 3
  fi
  echo "PREFLIGHT OK (cert lane)"
  exit 0
fi

# --- Flight only: the shared semantics -----------------------------------------------------
# In the breeze lane its problems are notes; in the flight lane they are STOPs.
fstop() { if [[ "$lane" == flight ]]; then stop "$@"; else note "$* (breeze needs no semantics)"; fi; }
if [[ -f "$LEANSEM_DIR/lakefile.toml" ]]; then
  rev=$(git -C "$LEANSEM_DIR" rev-parse --short HEAD 2>/dev/null || echo "?")
  if [[ $LHL_TRACK != elan ]]; then
    :
  elif [[ -z "$LEANSEM_GIT" ]]; then
    ok "semantics: $LEANSEM_DIR at $rev (ships with the skill)"
  else
    ok "semantics: $LEANSEM_DIR at $rev (pinned rev in config: $LEANSEM_REV)"
    [[ "$LEANSEM_REV" == main || "$LEANSEM_REV" == FIXME* ]] && warn "semantics rev is '$LEANSEM_REV', not a commit: pin one in config.env before relying on results"
  fi
  toolchain=$(cat "$LEANSEM_DIR/lean-toolchain" 2>/dev/null || true)
  if [[ -z "$toolchain" ]]; then
    fstop "semantics has no lean-toolchain file at $LEANSEM_DIR"
  elif command -v elan >/dev/null; then
    # Ask the toolchain itself rather than parse `elan toolchain list`, whose format varies
    # across elan versions.
    want=${toolchain##*:}
    have=$(cd "$LEANSEM_DIR" && lean --version 2>/dev/null | head -1)
    if [[ "$have" == *"${want#v}"* ]]; then
      ok "toolchain $toolchain installed ($have)"
    else fstop "toolchain $toolchain not usable in $LEANSEM_DIR (lean --version: ${have:-none}): run 'elan toolchain install $toolchain' (needs network; ask the human if the shell has none)"; fi
  fi
else
  msg="semantics not found at $LEANSEM_DIR: it ships with the skill (skills/code-proof/semantics -> ../.., the repository root); use a complete clone of the repository"
  fstop "$msg"
fi

# --- Languages: ready, lacking or missing -------------------------------------------------
# In the breeze lane the same status is a NOTE (the fork adds its caveat), never a STOP.
lw() { if [[ "$lane" == flight ]]; then warn "$@"; else note "$@"; fi; }
# The extension map names the folder under semantics/Languages/. Extend it with each new language.
# A .h is C or C++: H here, resolved once every file is seen (below). C++ goes to the folder
# cxx_lang names (scripts/cxx-lang.sh).
cxx=$(cxx_lang "$LEANSEM_DIR")
lang_of() {
  case "${1##*.}" in
    c) echo C ;;
    h) echo H ;;
    cc | cpp | cxx | c++ | C | hh | hpp | hxx | h++ | ipp | tcc | inl) echo "$cxx" ;;
    rs) echo Rust ;;
    go) echo Go ;;
    py | pyi) echo Python ;;
    java) echo Java ;;
    kt | kts) echo Kotlin ;;
    swift) echo Swift ;;
    m | mm) echo ObjC ;;
    js | mjs | cjs | jsx) echo JavaScript ;;
    ts | tsx) echo TypeScript ;;
    hs) echo Haskell ;;
    ml | mli) echo OCaml ;;
    zig) echo Zig ;;
    php | hack | hhi) echo Hack ;;
    cs) echo CSharp ;;
    erl | hrl) echo Erlang ;;
    ptx) echo Ptx ;;
    *) echo "" ;;
  esac
}
langs="" # space-separated set; bash 3.2 (macOS /bin/bash) has no associative arrays
add_lang() { case " $langs " in *" $1 "*) ;; *) langs="$langs $1" ;; esac }
unknown=()
py_files=() # Python sources, for the translation-coverage check below
# Build output and tool directories (config.env SOURCE_EXCLUDE_DIRS) hold no source to classify.
prune=()
for d in $SOURCE_EXCLUDE_DIRS; do prune+=(-not -path "*/$d/*"); done
for p in "$@"; do
  if [[ -d "$p" ]]; then
    while IFS= read -r f; do
      l=$(lang_of "$f")
      if [[ -n "$l" ]]; then add_lang "$l"; else unknown+=("$f"); fi
      [[ $l == Python && $f == *.py ]] && py_files+=("$f")
    done < <(find "$p" -type f "${prune[@]}")
  elif [[ -e "$p" ]]; then
    l=$(lang_of "$p")
    if [[ -n "$l" ]]; then add_lang "$l"; else unknown+=("$p"); fi
    [[ $l == Python && $p == *.py ]] && py_files+=("$p")
  else
    if [[ "$lane" == flight ]]; then stop "path not found: $p"; else note "path not found: $p"; fi
  fi
done
# Headers: C when the project has C sources and no C++ ones, else C++ (header-only included).
case " $langs " in
  *" H "*)
    langs=$(sed 's/ H / /' <<<" $langs ")
    [[ " $langs " == *" C "* ]] || add_lang "$cxx" # with C sources the headers are C, or C++ already present
    ;;
esac
if [[ " $langs " == *" C "* && " $langs " == *" $cxx "* ]]; then
  lw "mixed C and C++: .c files go to the C frontend (Languages/C, c2lhl.py), C++ files to the C++ one (Languages/$cxx/Frontend); .h headers count as C++ here. Record which language each target function is in (NOTES.md)"
fi
# Unknown files are fine when they are clearly not program source (build files, IDE projects,
# autotools inputs, docs, data).
not_source='(^|/)('"${BUILD_FILE_NAMES:+$BUILD_FILE_NAMES|}"'BUILD|WORKSPACE|MODULE\.bazel|meson\.build|CMakeLists\.txt|Makefile|Cargo\.(toml|lock)|go\.(mod|sum)|LICENSE|README|(CODE)?OWNERS|configure|\.gitignore|\.gitattributes|\.clang-format)[^/]*$|\.(md|txt|rst|json|toml|yaml|yml|bzl|cmake|lock|cfg|ini|thrift|proto|csv|svg|png|jpg|gif|lean|olean|cbp|vcxproj|vcxproj\.filters|vcproj|sln|pbxproj|xcworkspacedata|xcscheme|xcsettings|plist|pc\.in|m4|am|in|ac|def|rc|mk|pdf|patch|diff)$|\.xcodeproj/'
src_unknown=$(printf '%s\n' "${unknown[@]+"${unknown[@]}"}" | grep -vE "$not_source" | grep -v '^$' | head -5)
if [[ -n "$src_unknown" ]]; then
  lw "files of no known language (first ones below). If they are source, treat the language as missing (flight/FLIGHT.md step 4, references/new-language.md) and add it to lang_of here
$(sed 's/^/        /' <<<"$src_unknown")"
fi
if [[ "$lane" == flight && -z "$langs" && -z "$src_unknown" ]]; then
  stop "no source files found in: $*"
fi
oracle_builds() {
  awk '
    /^[[:space:]]*builds[[:space:]]*=[[:space:]]*\[/ { in_b = 1 }
    in_b {
      sub(/#.*/, "")
      while (match($0, /"[^"]*"/)) {
        print substr($0, RSTART + 1, RLENGTH - 2)
        $0 = substr($0, RSTART + RLENGTH)
      }
      if ($0 ~ /\]/) exit
    }
  ' "$1"
}
oracle_string() { # oracle_string KEY FILE: a top-level `KEY = "..."` value
  awk -v k="$1" '$0 ~ "^[[:space:]]*" k "[[:space:]]*=[[:space:]]*\"" {
    sub(/^[^"]*"/, ""); sub(/".*/, ""); print; exit }' "$2"
}
# The Python pin, as oracle.py's check() reads it: the build string is one of `builds`; a build
# naming a git commit (sys._git[2]) names a prefix of upstream_commit; a build naming none is
# the release `version` itself (so a vendor build such as 3.12.15+meta must name its commit).
py_version="" py_commit="" py_builds=() py_resolved="" probe_ver="" probe_commit=""
py_probe() { # py_probe INTERP: sets probe_ver and probe_commit; fails when INTERP does not run
  local out
  probe_ver="" probe_commit=""
  command -v "$1" >/dev/null 2>&1 || return 1
  out=$("$1" -c 'import sys; print(sys.version.split()[0]); print(getattr(sys, "_git", ("", "", ""))[2])' 2>/dev/null) || return 1
  {
    IFS= read -r probe_ver
    IFS= read -r probe_commit
  } <<<"$out"
  [[ -n $probe_ver ]]
}
py_reject_reason() { # py_reject_reason VER COMMIT: prints why the build is not pinned, else nothing
  local b found=""
  for b in "${py_builds[@]}"; do
    [[ "$1" == "$b" ]] && found=1
  done
  if [[ -z $found ]]; then
    echo "$1, not a pinned build [$(py_pinned)]"
  elif [[ -n $2 && -n $py_commit && $py_commit != "$2"* ]]; then
    echo "$1 built from commit $2, not upstream_commit $py_commit"
  elif [[ -z $2 && $1 != "$py_version" ]]; then
    echo "$1 names no build commit; only the release $py_version may"
  fi
}
py_pinned() {
  local IFS=,
  echo "${py_builds[*]}" | sed 's/,/, /g'
}
same_minor_drift() { # same_minor_drift VER: VER is the pinned minor at another patch level
  [[ -n $py_version && $1 == "${py_version%.*}".* && $1 != "$py_version" && $1 != "$py_version"+* ]]
}
py_candidates() { # pinned-interpreter candidates, best first, when LEANSEM_PYTHON is unset
  local mm="${py_version%.*}" c
  [[ -n $py_version ]] || return 0
  command -v "python$mm" 2>/dev/null
  if command -v uv >/dev/null 2>&1; then
    UV_PYTHON_DOWNLOADS=never uv python find "$py_version" 2>/dev/null
  fi
  for c in "$HOME/.local/share/uv/python/cpython-$py_version-"*/bin/python3; do
    [[ -x $c ]] && echo "$c"
  done
}
check_python_pin() {
  local oracle="$1" interp="${LEANSEM_PYTHON:-python3}" have="" why="" c abs drift="" remedy
  local seen=" "
  py_version=$(oracle_string version "$oracle")
  py_commit=$(oracle_string upstream_commit "$oracle")
  if py_probe "$interp"; then
    have=$probe_ver
    why=$(py_reject_reason "$probe_ver" "$probe_commit")
    if [[ -z $why ]]; then
      ok "Python interpreter: $interp ($have) matches $oracle"
      py_resolved=$interp
      return
    fi
  fi
  if [[ -n "${LEANSEM_PYTHON:-}" ]]; then # the human's explicit choice: report it, never override it
    if [[ -z $have ]]; then
      stop "Python interpreter: $interp not found; $oracle pins [$(py_pinned)] (set LEANSEM_PYTHON)"
    else
      stop "Python interpreter: LEANSEM_PYTHON=$interp is $why in $oracle (set LEANSEM_PYTHON to a pinned build)"
    fi
    return
  fi
  same_minor_drift "$have" && drift="$interp is $have"
  while IFS= read -r c; do
    [[ -n $c && $seen != *" $c "* ]] || continue
    seen+="$c "
    py_probe "$c" || continue
    if [[ -z $(py_reject_reason "$probe_ver" "$probe_commit") ]]; then
      abs=$(command -v "$c")
      [[ $abs == /* ]] || abs="$(cd "$(dirname "$abs")" && pwd)/$(basename "$abs")"
      warn "Python interpreter: $interp is ${have:-missing} (unpinned); using pinned $abs ($probe_ver) — run: export LEANSEM_PYTHON=$(printf '%q' "$abs")"
      py_resolved=$abs
      return
    fi
    [[ -z $drift ]] && same_minor_drift "$probe_ver" && drift="$c is $probe_ver"
  done < <(py_candidates)
  remedy="uv python install $py_version && export LEANSEM_PYTHON=\"\$(uv python find $py_version)\""
  if command -v uv >/dev/null 2>&1; then
    remedy="Install the pin and point at it: $remedy"
  else
    remedy="uv is not installed: install uv (https://docs.astral.sh/uv/), then run: $remedy"
  fi
  stop "Python interpreter: $interp is ${have:-missing}${why:+ ($why)}, and no pinned build [$(py_pinned)] of $oracle was found (python${py_version%.*} on PATH, uv python find, uv-managed installs)${drift:+; same-minor patch drift: $drift, the pin is exactly $py_version}. $remedy"
}
check_interpreter_pin() {
  local lang="$1" oracle="$2" interp="" env_var="" have="" b pinned="" matched=0
  local builds=()
  while IFS= read -r b; do
    [[ -n "$b" ]] && builds+=("$b")
  done < <(oracle_builds "$oracle")
  [[ ${#builds[@]} -gt 0 ]] || return 0
  case "$lang" in
    Python)
      py_builds=("${builds[@]}")
      check_python_pin "$oracle"
      return
      ;;
    Go)
      interp="${LEANSEM_GO:-go}"
      env_var="LEANSEM_GO"
      if command -v "$interp" >/dev/null 2>&1; then
        have=$("$interp" version 2>/dev/null | sed 's/^go version //' || true)
      fi
      ;;
    JavaScript)
      interp="${LEANSEM_NODE:-node}"
      env_var="LEANSEM_NODE"
      if command -v "$interp" >/dev/null 2>&1; then
        have=$("$interp" --version 2>/dev/null || true)
      fi
      ;;
    *) return 0 ;;
  esac
  for b in "${builds[@]}"; do
    pinned="${pinned:+$pinned, }$b"
    [[ "$have" == "$b" ]] && matched=1
  done
  if [[ $matched -eq 1 ]]; then
    ok "$lang interpreter: $interp ($have) matches $oracle"
  elif [[ -z "$have" ]]; then
    stop "$lang interpreter: $interp not found; $oracle pins [$pinned] (set $env_var)"
  else
    stop "$lang interpreter: $interp is $have, not a pinned build [$pinned] in $oracle (set $env_var to a pinned build)"
  fi
}
# Translation coverage (flight, step 4's gate asked now): a frontend with --report-all says,
# without translating, which functions it accepts. A rejection is a STOP for the human's choice
# (build the semantics, breeze now, or park); CODE_PROOF_BUILD_APPROVED=1 (or the older
# ANTONY_BUILD_APPROVED=1) makes it a WARN once building is approved.
check_coverage_python() {
  local fe="$1/Frontend/py2lhl.py" py="${py_resolved:-${LEANSEM_PYTHON:-python3}}" f out rc line n m c k
  local ok_n=0 total=0 failed=0 missing="" files=0 checked=0
  [[ ${#py_files[@]} -eq 0 ]] && return
  "$py" -c '' 2>/dev/null || return # no runnable interpreter: the pin check above said so
  if [[ ! -f "$fe" ]] || ! grep -q -- '--report-all' "$fe"; then
    note "Python coverage: this semantics' frontend has no --report-all; step 4 finds the gaps"
    return
  fi
  for f in "${py_files[@]}"; do
    files=$((files + 1))
    if [[ $files -gt 200 ]]; then
      note "Python coverage: checked the first 200 files only"
      break
    fi
    out=$(timeout 120 "$py" "$fe" --src "$f" --report-all --json 2>/dev/null)
    rc=$?
    if [[ $rc -ne 0 && $rc -ne 3 ]]; then
      failed=$((failed + 1))
      continue
    fi
    line=$("$py" -c 'import json, sys
t = json.load(sys.stdin)["totals"]
print(t["functions_translating"], t["functions_total"], ";".join(t["distinct_constructs"]))' <<<"$out" 2>/dev/null) || {
      failed=$((failed + 1))
      continue
    }
    read -r n m c <<<"$line"
    ok_n=$((ok_n + n)) total=$((total + m)) checked=$((checked + 1))
    while IFS= read -r -d ';' k; do # construct names may hold spaces ("call of a local")
      [[ -n $k && ";$missing;" != *";$k;"* ]] && missing="${missing:+$missing;}$k"
    done <<<"$c;"
  done
  [[ $failed -gt 0 ]] && warn "Python coverage: the frontend's report failed on $failed file(s); step 4 checks them"
  if [[ $checked -eq 0 ]]; then
    return # every report failed (warned above): nothing to count
  elif [[ -z "$missing" ]]; then
    ok "Python coverage: $ok_n/$total functions translate"
  else
    local msg="Python coverage: $ok_n/$total functions translate; missing constructs: ${missing//;/, } (per file: $fe --src FILE --report-all)"
    if [[ "${CODE_PROOF_BUILD_APPROVED:-${ANTONY_BUILD_APPROVED:-}}" == 1 ]]; then
      warn "$msg. Building approved: step 4 extends the semantics"
    else
      stop "$msg. Flight's step 4 gate: build the semantics first (days), run breeze now, or park. Ask the human; after approval to build, rerun with CODE_PROOF_BUILD_APPROVED=1"
    fi
  fi
}
for l in $langs; do
  d="$LEANSEM_DIR/Languages/$l"
  if [[ ! -d "$d" ]]; then
    lw "$l: missing (no Languages/$l/). Build it in step 4: propose the trusted suite and reference pin first (references/new-language.md)"
    continue
  fi
  have=() lack=()
  [[ -f "$d/oracle.toml" ]] && have+=(oracle.toml) || lack+=(oracle.toml)
  frontend_files=$(find "$d/Frontend" -type f -not -name .gitkeep -not -name FEATURES.md 2>/dev/null | wc -l | tr -d ' ')
  [[ "$frontend_files" -gt 0 ]] && have+=(frontend) || lack+=(frontend)
  [[ -f "$d/Frontend/FEATURES.md" ]] && have+=(FEATURES.md) || lack+=(FEATURES.md)
  # A differential harness: handwritten conformance programs the oracle runs. A track with a
  # read-only semantics ships it tested, without its corpora.
  if [[ $LHL_TRACK == elan ]]; then
    conf=$(find "$d/Conformance/handwritten" -type f -not -name .gitkeep 2>/dev/null | wc -l | tr -d ' ')
    [[ "$conf" -gt 0 ]] && have+=(conformance) || lack+=(conformance)
  fi
  if [[ ${#lack[@]} -eq 0 ]]; then
    ok "$l: ready (${have[*]}) in $d"
  else
    lw "$l: lacking ${lack[*]}${have[*]+ (has ${have[*]})}. Extend it in step 4 (references/new-language.md)"
  fi
  if [[ "$lane" == flight && -f "$d/oracle.toml" ]]; then
    check_interpreter_pin "$l" "$d/oracle.toml"
  fi
  [[ "$lane" == flight && $l == Python ]] && check_coverage_python "$d"
done

if [[ "$lane" == breeze ]]; then
  # The picked concurrent semantics: their libraries, built now rather than at the first check.
  for sem in ${semantics//,/ }; do
    case $sem in sc) lib=BreezeSc ;; *) continue ;; esac
    if [[ $stops -eq 0 ]] && command -v lake >/dev/null; then
      if build_out=$(cd "$BREEZE_LEAN" && lake build "$lib" 2>&1); then
        ok "lake build $lib in breeze/lean ($sem)"
      else stop "lake build $lib failed in $BREEZE_LEAN:
$(tail -15 <<<"$build_out" | sed 's/^/        /')"; fi
    fi
  done
  [[ $stops -gt 0 ]] && {
    echo
    echo "PREFLIGHT: $stops STOP(s). Report them to the human and wait."
    exit 3
  }
  echo
  echo "PREFLIGHT OK (breeze lane)"
  exit 0
fi

# --- Network and the tools later steps need -------------------------------------------------
# Each check is a WARN: the step that needs it STOPs then. Knowing now avoids discovering a
# missing proxy or tool hours in.
skip_net=""
if [[ -n $skip_net ]]; then
  :
elif [[ $LHL_TRACK == elan ]]; then
  if [[ -n "$LEANSEM_GIT" ]]; then
    if timeout 20 git ls-remote "$LEANSEM_GIT" HEAD >/dev/null 2>&1; then
      ok "network: $LEANSEM_GIT reachable"
    else warn "network: $LEANSEM_GIT not reachable (credentials? proxy? config.env); build against the local checkout (init-project.sh default)"; fi
  fi
  if timeout 20 git ls-remote https://github.com/leanprover-community/mathlib4 HEAD >/dev/null 2>&1; then
    ok "network: github.com over https reachable (mathlib, comparator, corpora)"
  else warn "network: github.com over https not reachable: export HTTPS_PROXY (config.env) before lake update"; fi
  if command -v gh >/dev/null && git -C "$LEANSEM_DIR" remote get-url origin >/dev/null 2>&1; then
    ok "publishing: gh and the semantics checkout's origin remote (pull requests: semantics/AGENTS.md)"
  else warn "publishing: $(command -v gh >/dev/null || echo 'no gh; ')$(git -C "$LEANSEM_DIR" remote get-url origin >/dev/null 2>&1 || echo 'no origin remote in the semantics checkout; ')semantics changes cannot be offered upstream from here (step 4): tell the human now"; fi
fi
# Statement pinning (step 6): the toolchain's own `lake comparator` where it can run, else (an
# older Lean on the elan track) the standalone tools setup-pin-tools.sh builds (pin-check.sh).
if [[ -z $skip_net ]]; then
  pin_how=$("$here/scripts/pin-check.sh" --probe 2>/dev/null) || true
  case $pin_how in
    builtin) ok "pin tools: built-in lake comparator (sandbox: ${COMPARATOR_BWRAP:-bwrap})" ;;
    standalone*)
      note "pin tools: no built-in lake comparator: ${pin_how#standalone }"
      tag() { git -C "$PIN_TOOLS_DIR/$1" describe --tags --exact-match 2>/dev/null || echo none; }
      if [[ -x "$PIN_TOOLS_DIR/comparator/.lake/build/bin/comparator" && -x "$PIN_TOOLS_DIR/landrun/landrun" ]]; then
        if [[ $(tag comparator) == "$COMPARATOR_REV" && $(tag lean4export) == "$LEAN4EXPORT_REV" ]]; then
          ok "pin tools: comparator and landrun in $PIN_TOOLS_DIR"
        else warn "pin tools: comparator $(tag comparator) and lean4export $(tag lean4export), config.env wants $COMPARATOR_REV and $LEAN4EXPORT_REV (the Lean version): run scripts/setup-pin-tools.sh again before step 6"; fi
      else warn "pin tools: not built; run scripts/setup-pin-tools.sh before step 6 (needs go: $(command -v go || echo missing))"; fi
      ;;
    *) warn "pin tools: ${pin_how#none }: statements cannot be pinned (step 6) here; say so in TRUST.md" ;;
  esac
fi

# --- Machine ------------------------------------------------------------------------------
disk_check
budget="memory guard: $MEMGUARD_SLOTS slot(s) x $MEMGUARD_MAX, $MEMGUARD_THREADS Lean threads each, effective ${MEMGUARD_EFFECTIVE_RAM_GB} GiB (host ${MACHINE_RAM_GB} GiB), reserve ${MEMGUARD_RESERVE_GB} GiB / $MACHINE_CPUS CPUs: at most $MEMGUARD_SLOTS building subagents at once"
ok "$budget"
if guard_out=$("$here/scripts/memguard.sh" --probe 2>&1); then
  ok "memory guard: $guard_out"
else
  stop "memory guard: $guard_out"
fi
if command -v jq >/dev/null; then ok "jq: $(command -v jq)"; else warn "jq missing: the compiler pin (scripts/cdb-oracle-pin.sh) needs it"; fi

echo
if [[ $stops -gt 0 ]]; then
  echo "PREFLIGHT: $stops STOP(s). Report them to the human and wait."
  exit 3
fi
echo "PREFLIGHT OK"
