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

# Scaffold a verification project (default .code-proof/flight/) from templates/project.
# Usage: init-project.sh [--git | --semantics SEMDIR] NAME [DIR]
#   NAME  Lake package name, e.g. LedgerVerify
#   DIR   where to create it (default .code-proof/flight); refuses to overwrite an existing project.
#   --git require the semantics by git URL and rev instead of the local checkout
#         <skill>/semantics (the default: it works offline and is where step 4 extends the
#         semantics). Only where config.env names a semantics repository (LEANSEM_GIT,
#         LEANSEM_REV); empty, the semantics ships with the skill.
#   --semantics SEMDIR  require the semantics checkout at SEMDIR (e.g. your own worktree of
#         it) instead of <skill>/semantics.
# Fills the semantics require and the toolchain from config.env and the semantics repo,
# creates one module root per lean_lib, and leaves FIXMEs where a human must decide.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck source=../config.env
source "$here/config.env" # sets LEANSEM_DIR and LHL_TRACK
use_git=0
if [[ "${1:-}" == --git ]]; then
  use_git=1
  shift
elif [[ "${1:-}" == --semantics ]]; then
  [[ -f "${2:-}/lakefile.toml" ]] || {
    echo "init-project: --semantics needs a semantics checkout (a directory with lakefile.toml): ${2:-}"
    exit 2
  }
  LEANSEM_DIR="$2"
  LHL_TRACK=elan
  shift 2
fi
[[ $use_git == 1 ]] && LHL_TRACK=elan
name="${1:?usage: init-project.sh [--git | --semantics SEMDIR] NAME [DIR]}"
dir="${2:-.code-proof/flight}"
[[ "$name" =~ ^[A-Za-z][A-Za-z0-9_]*$ ]] || {
  echo "init-project: NAME must match ^[A-Za-z][A-Za-z0-9_]*$ (a Lake package name)"
  exit 2
}
for f in lakefile.toml NOTES.md LOG.md TRUST.md DECISIONS.md obligations.toml check.sh; do
  [[ -e "$dir/$f" ]] && {
    echo "init-project: $dir/$f exists; not overwriting a project"
    exit 1
  }
done
if [[ $use_git == 1 || ! -f "$LEANSEM_DIR/lakefile.toml" ]] && [[ -z "$LEANSEM_GIT" || -z "$LEANSEM_REV" ]]; then
  if [[ -f "$LEANSEM_DIR/lakefile.toml" ]]; then
    echo "init-project: --git needs a semantics repository in config.env (LEANSEM_GIT, LEANSEM_REV); none is set, so use the local semantics (the default)."
  else echo "init-project: no semantics at $LEANSEM_DIR, and no semantics repository in config.env to require instead."; fi
  exit 1
fi
# Escape a value for the replacement side of sed s|...|...| (backslash, delimiter, &).
esc() { printf '%s' "$1" | sed -e 's/[\\|&]/\\&/g'; }
mkdir -p "$dir"
cp -R "$here/templates/project/." "$dir/"
# Stored without its dot: agent-market packaging drops files named .gitignore.
mv "$dir/gitignore" "$dir/.gitignore"
if [[ $use_git == 1 || ! -f "$LEANSEM_DIR/lakefile.toml" ]]; then
  source_line="git = \"$LEANSEM_GIT\"\nrev = \"$LEANSEM_REV\""
else
  source_line="path = \"$(cd "$LEANSEM_DIR" && pwd -P)\""
fi
sed -i.bak -e "s|@@PROJECT@@|$(esc "$name")|g" -e "s|@@LEANSEM_PACKAGE@@|$(esc "$LEANSEM_PACKAGE")|g" \
  -e "s|^# @@LEANSEM_SOURCE@@.*|$(esc "$source_line")|" \
  "$dir/lakefile.toml" && rm "$dir/lakefile.toml.bak"
# sed wrote a literal \n between git and rev; make it a newline.
python3 - "$dir/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read().replace("\\n", "\n")
open(p, "w").write(s)
PY
sed -i.bak -e "s|@@SKILL_DIR@@|$(esc "$here")|g" "$dir/check.sh" && rm "$dir/check.sh.bak"
chmod +x "$dir/check.sh"
# Same toolchain as the semantics, or nothing links.
if [[ -f "$LEANSEM_DIR/lean-toolchain" ]]; then
  cp "$LEANSEM_DIR/lean-toolchain" "$dir/"
else echo "FIXME: copy lean-toolchain from the semantics repo" >"$dir/lean-toolchain"; fi
# Module roots: one per lean_lib in the generated lakefile (single source of truth); the
# Pinned lib's root lives under pinned/ with the challenge.
libs=$(awk '/^\[\[lean_lib\]\]/ {l=1; next} l && /^name = / {gsub(/"/, "", $3); print $3; l=0}' "$dir/lakefile.toml")
for lib in $libs; do
  [[ "$lib" == Pinned ]] && continue
  mkdir -p "$dir/$lib"
  # git keeps no empty directory, and Lake fails on a missing glob root: keep it in a clone.
  touch "$dir/$lib/.gitkeep"
  # Imports must come first in a Lean file; add them above this comment.
  echo "-- $lib: the root module. Add 'import $lib.<Sub>' lines above this comment." >"$dir/$lib.lean"
done
mkdir -p "$dir/oracle"
echo "$(date '+%Y-%m-%d %H:%M') [start] project $name created by init-project.sh" >>"$dir/LOG.md"
echo "Created $dir. Next:"
echo "  1. Pin the reference implementation into $dir/oracle (C or C++ from the build's compilation database: $here/scripts/cdb-oracle-pin.sh --out $dir/oracle --mode <mode> compile_commands.json [file]; others: references/oracle-pin.md)"
if [[ $LHL_TRACK == elan ]]; then
  echo "  2. cd $dir && lake update && $here/scripts/memguard.sh lake build   (behind a proxy, export HTTPS_PROXY first: config.env)"
  echo "     The semantics checkout builds with the project's dependencies: ln -sfn \"\$PWD/.lake/packages\" $LEANSEM_DIR/.lake/packages (if it has none)"
  echo "     Thousands of mathlib-cache curl errors (\"unregistered scheme\") during lake update are harmless when the build then passes; if it hangs, see references/proofs.md \"Heavy gates\""
fi
echo "  3. Fill NOTES.md ## Brief; record the production build mode there; commit; run ./check.sh --allow-pending"
echo "  Progress: STATUS.md (scripts/status.py, from obligations.toml); status any time: $here/scripts/status.sh $dir"
echo "  Questions for the human: DECISIONS.md"
# Drafts stay out of the repository until approved: .code-proof/drafts/ beside the project, excluded
# from git (a project elsewhere gets <DIR>.drafts/).
drafts="${dir%/}.drafts"
ws=$(basename "$(dirname "$dir")")
if [[ "$(basename "$dir")" == flight && ($ws == .code-proof || $ws == .antony) ]]; then # .antony: before the rename
  drafts="$(dirname "$dir")/drafts"
  # Anchored at the repository root, so a project in a subdirectory needs its prefix.
  if exclude=$(cd "$(dirname "$dir")/.." && git rev-parse --path-format=absolute --git-path info/exclude 2>/dev/null) &&
    prefix=$(cd "$(dirname "$dir")/.." && git rev-parse --show-prefix); then
    mkdir -p "$(dirname "$exclude")"
    rule="/${prefix}$ws/drafts/"
    grep -qxF "$rule" "$exclude" 2>/dev/null || echo "$rule" >>"$exclude"
  fi
fi
mkdir -p "$drafts"
echo "  Drafts (properties, readings) stay out of the repository until approved: $drafts/"
