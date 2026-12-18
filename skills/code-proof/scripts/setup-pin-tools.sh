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

# Build the statement-pinning tools once per machine, outside every project:
# comparator and lean4export at the tags in config.env, and landrun (comparator's sandbox).
# Needed only where the toolchain has no usable built-in `lake comparator` (Lean before 4.35,
# or no bwrap) on the elan track; otherwise pin-check.sh uses the built-in one and this exits 0.
# Usage: setup-pin-tools.sh [PROJECT_DIR]   (idempotent; needs network, git, go and elan)
#   PROJECT_DIR (default .) is where pin-check.sh will run: its Lean decides.
# Output: $PIN_TOOLS_DIR/{comparator,lean4export,landrun}; pin-check.sh finds them there.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
how=$("$here/scripts/pin-check.sh" --probe "${1:-.}") || {
  echo "STOP  ${how#none }."
  exit 3
}
if [[ $how == builtin ]]; then
  echo "pin tools: the toolchain's built-in lake comparator (bwrap) serves pin-check.sh; nothing to build"
  exit 0
fi
# Elan builds only: no other track's toolchain or .olean directories may leak into them.
unset LEAN_PATH LEAN_SYSROOT LAKE_OVERRIDE_LEAN
export LHL_DIST=elan PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
# shellcheck source=../config.env
source "$here/config.env"
mkdir -p "$PIN_TOOLS_DIR"
cd "$PIN_TOOLS_DIR"
clone() { # repo rev dir; a checkout at another tag (an older Lean) is replaced
  if [[ -d "$3/.git" && $(git -C "$3" describe --tags --exact-match 2>/dev/null) != "$2" ]]; then
    echo "$3: not at $2, replacing it"
    rm -rf "$3"
  fi
  if [[ ! -d "$3/.git" ]]; then
    git -c advice.detachedHead=false clone -q --depth 1 --branch "$2" "$1" "$3"
  fi
}
clone "$COMPARATOR_GIT" "$COMPARATOR_REV" comparator
clone "$LEAN4EXPORT_GIT" "$LEAN4EXPORT_REV" lean4export
(cd comparator && lake build)
(cd lean4export && lake build)
if [[ ! -x landrun/landrun ]]; then
  command -v go >/dev/null || {
    echo "STOP  go missing: landrun (comparator's sandbox) is a Go program"
    exit 3
  }
  [[ -d landrun/.git ]] || git clone -q --depth 1 "$LANDRUN_GIT" landrun
  (cd landrun && go build -o landrun ./cmd/landrun)
fi
echo "pin tools ready in $PIN_TOOLS_DIR:"
echo "  comparator  $(git -C comparator describe --tags 2>/dev/null)"
echo "  lean4export $(git -C lean4export describe --tags 2>/dev/null)"
echo "  landrun     $(landrun/landrun --version 2>/dev/null | head -1)"
