#!/usr/bin/env bash
# Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
# SPDX-License-Identifier: Apache-2.0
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

# Scaffold a standalone cert-lane verification project outside proofcert's tree.
# Usage: init-cert-project.sh [--prebuilt] [--proofcert DIR] NAME [DIR]
#   --prebuilt      omit [[require]] from lakefile.toml (CompCert and SafeCompCert are prebuilt and
#                   arrive via LEAN_PATH)
#   --proofcert DIR path to proofcert checkout or release export (default: parent of this script's verifier/)
#   NAME            Lake package / root module name (e.g. RingBufCert)
#   DIR             destination directory (default: .cert)
set -euo pipefail

usage() {
  echo "usage: init-cert-project.sh [--prebuilt] [--proofcert DIR] NAME [DIR]" >&2
  exit 2
}

here="$(cd "$(dirname "$0")/.." && pwd)"
pc="$(cd "$here/.." && pwd)"
prebuilt=0
while [[ $# -gt 0 ]]; do
  case $1 in
    --prebuilt) prebuilt=1 && shift ;;
    --proofcert) pc="${2:?}" && shift 2 ;;
    -h | --help) usage ;;
    -*) usage ;;
    *) break ;;
  esac
done
[[ $# -ge 1 && $# -le 2 ]] || usage
name=$1
dir="${2:-.cert}"
[[ "$name" =~ ^[A-Za-z][A-Za-z0-9_]*$ ]] || {
  echo "init-cert-project: NAME must match ^[A-Za-z][A-Za-z0-9_]*$" >&2
  exit 2
}
[[ -f "$pc/verifier/lakefile.toml" ]] || {
  echo "init-cert-project: $pc has no verifier/lakefile.toml" >&2
  exit 1
}
pc="$(cd "$pc" && pwd -P)"
for f in lakefile.toml check.sh C_MODIFICATIONS.md statements.txt native_decide_allow.txt; do
  [[ -e "$dir/$f" ]] && {
    echo "init-cert-project: $dir/$f exists; not overwriting a project" >&2
    exit 1
  }
done

esc() { printf '%s' "$1" | sed -e 's/[\\|&]/\\&/g'; }
mkdir -p "$dir/$name" "$dir/safec"
cp -R "$here/templates/project/." "$dir/"
mv "$dir/gitignore" "$dir/.gitignore"

if [[ $prebuilt == 1 ]]; then
  python3 - "$dir/lakefile.toml" <<'PY'
import re, sys
p = sys.argv[1]
s = open(p).read()
s, n = re.subn(
    r"# The shared proofcert verifier.*?@@PROOFCERT_SOURCE@@[^\n]*\n",
    "# CompCert and SafeCompCert are prebuilt and arrive via LEAN_PATH: no require.\n",
    s,
    flags=re.S,
)
assert n == 1, "templates/project/lakefile.toml changed"
open(p, "w").write(s)
PY
else
  sed -i.bak -e "s|^# @@PROOFCERT_SOURCE@@.*|path = \"$(esc "$pc/verifier")\"|" "$dir/lakefile.toml" && rm "$dir/lakefile.toml.bak"
fi

for f in lakefile.toml check.sh statements.txt; do
  sed -i.bak -e "s|@@PROJECT@@|$(esc "$name")|g" -e "s|@@PROOFCERT_DIR@@|$(esc "$pc")|g" "$dir/$f" && rm "$dir/$f.bak"
done
chmod +x "$dir/check.sh"
cp "$pc/verifier/lean-toolchain" "$dir/lean-toolchain"
printf -- '-- %s: root module. Import your Spec, Proof, and Provenance modules here.\n' "$name" >"$dir/$name.lean"
touch "$dir/$name/.gitkeep" "$dir/safec/.gitkeep"

echo "Created standalone cert project $name in $dir."
echo "Next: cd $dir && ./check.sh"
