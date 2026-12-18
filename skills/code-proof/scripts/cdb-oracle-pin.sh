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

# Pin the production compiler for a C or C++ source from a compilation database
# (compile_commands.json, from CMake's CMAKE_EXPORT_COMPILE_COMMANDS, Bear, or any build system's
# export): extract the exact compiler, flags and target triple, and write the project's oracle
# overlay.
# Usage: cdb-oracle-pin.sh [--out DIR] [--label LABEL] [--mode MODE] [--root DIR] DB [SOURCE_FILE]
#   DB           the compilation database of the production build
#   SOURCE_FILE  the file whose command line to pin (default: the first C++ source, else the first .c)
#   --out        where to write (default .code-proof/flight/oracle)
#   --label      what is pinned, in the build's terms (a target name; default: the source file)
#   --mode       the build mode production ships, as confirmed by the human (e.g. Release)
#   --root       the directory relative "directory" fields resolve against (default: DB's folder)
# Writes:
#   compile_commands.json    the database, every "directory" absolute (the frontend reads it)
#   pinned-command.json      the chosen entry (input to oracle_pin.py)
#   oracle.overlay.toml      launcher, compiler, version, target, std, every flag, impl-defined facts
#   oracle-modes.sh          compiles a test program at -O0, -O2 and with UBSan, production flags
# The overlay is compared with the semantics' pin (Languages/C or the C++ folder cxx_lang names,
# scripts/cxx-lang.sh): a different -std, -D or -fsigned-char changes the program being verified.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck source=../config.env
source "$here/config.env"
# shellcheck source=cxx-lang.sh
source "$here/scripts/cxx-lang.sh"
usage="usage: cdb-oracle-pin.sh [--out DIR] [--label LABEL] [--mode MODE] [--root DIR] DB [SOURCE_FILE]"

out=".code-proof/flight/oracle"
if [[ ! -d .code-proof/flight ]]; then # a project from before the renames
  if [[ -d .antony/flight ]]; then
    out=".antony/flight/oracle"
  elif [[ -d .lhl ]]; then
    out=".lhl/oracle"
  fi
fi
label=""
mode=""
root=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --out | --label | --mode | --root)
      [[ $# -ge 2 ]] || {
        echo "$usage" >&2
        exit 2
      }
      case "$1" in
        --out) out="$2" ;;
        --label) label="$2" ;;
        --mode) mode="$2" ;;
        --root) root="$2" ;;
      esac
      shift 2
      ;;
    -h | --help)
      sed -n '2,19p' "$0"
      exit 0
      ;;
    -*)
      echo "$usage" >&2
      exit 2
      ;;
    *) break ;;
  esac
done
db="${1:?$usage}"
src="${2:-}"
for t in jq python3; do
  command -v "$t" >/dev/null || {
    echo "STOP  $t missing"
    exit 3
  }
done
[[ -f "$db" ]] || {
  echo "STOP  no compilation database at $db"
  exit 3
}
[[ -n "$root" ]] || root="$(dirname "$db")"
root="$(cd "$root" && pwd)"
mkdir -p "$out"

# 1. The database, with every "directory" absolute (written via a temporary file: DB may be the
#    output file itself).
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
jq --arg r "$root" 'map(.directory |= (if . == null or . == "." then $r elif startswith("/") then . else ($r + "/" + .) end))' "$db" >"$tmp"
mv "$tmp" "$out/compile_commands.json"
echo "   $(jq length "$out/compile_commands.json") entries"

# 2. One entry: the requested source, else the first .cpp/.cc entry, else the first .c one.
if [[ -n "$src" ]]; then
  # Match a whole path component: "a.cpp" must not pick "data.cpp".
  entry=$(jq --arg s "$src" '[.[] | select(.file == $s or (.file | endswith("/" + $s)))][0]' "$out/compile_commands.json")
else
  entry=$(jq '([.[] | select(.file | test("\\.(cpp|cc|cxx)$"))] + [.[] | select(.file | test("\\.c$"))])[0]' "$out/compile_commands.json")
fi
[[ "$entry" != null ]] || {
  echo "STOP  no entry for ${src:-a .cpp or .c source} in the database"
  exit 3
}
echo "$entry" >"$out/pinned-command.json"
[[ -n "$label" ]] || label=$(jq -r .file "$out/pinned-command.json")

# 3-4. Parse the entry and write the overlay and oracle-modes.sh. The parsing and quoting
#      rules (shell-split commands, recursive @argsfiles, launchers, wrappers naming the
#      compiler) are in oracle_pin.py's docstring.
echo "== pinned"
CODE_PROOF_CXX_LANG=$(cxx_lang "$LEANSEM_DIR") python3 "$here/scripts/oracle_pin.py" "$out/pinned-command.json" "$out" "$label" "$mode" || exit 3
echo "   wrote     $out/{compile_commands.json,pinned-command.json,oracle.overlay.toml,oracle-modes.sh}"
echo
# A .c entry is C: its rules are Languages/C (frontend c2lhl.py), never C++'s.
lang=$(cxx_lang "$LEANSEM_DIR")
[[ "$(jq -r .file "$out/pinned-command.json")" == *.c ]] && lang=C
echo "Next: compare oracle.overlay.toml with $LEANSEM_DIR/Languages/$lang/oracle.toml."
echo "Any difference in compiler version, std, target or a semantic flag is a STOP for the human."
[[ -n "$mode" ]] || echo "No --mode given: record the production build mode, confirmed by the human, in NOTES.md."
