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

# Cold check of every commit in a range, as CI and a fresh clone see it: each commit is
# exported with `git archive` (tracked files only: an empty directory, an untracked file or
# a stale build in the working checkout cannot make it pass) into a scratch directory and
# built there, then a gate command runs in it.
# Usage: commit-check.sh REPO BASE [HEAD] [-- GATE...]
#   REPO  a Lake project (the semantics checkout, or a project)
#   BASE  commits after BASE are checked, up to HEAD (default HEAD)
#   GATE  command run in each export after `lake build` (default: none), e.g.
#         -- ci/check.sh C
# The dependencies (.lake/packages) are copied from REPO (reflink where the filesystem
# allows), so no network is needed; REPO must have built once.
# Exit 0 only if every commit builds and passes the gate. Not a substitute for CI: it
# runs on this machine's toolchains and oracles.
set -uo pipefail
repo="${1:?usage: commit-check.sh REPO BASE [HEAD] [-- GATE...]}"
base="${2:?base commit}"
shift 2
head=HEAD
if [[ $# -gt 0 && "$1" != -- ]]; then
  head=$1
  shift
fi
[[ "${1:-}" == -- ]] && shift
gate=("$@")
here="$(cd "$(dirname "$0")/.." && pwd)"
repo=$(cd "$repo" && pwd)
for ref in "$base" "$head"; do
  git -C "$repo" rev-parse --verify --quiet "$ref^{commit}" >/dev/null || {
    echo "commit-check: not a commit in $repo: $ref"
    exit 2
  }
done
commits=$(git -C "$repo" rev-list --reverse "$base..$head") || exit 2
[[ -n "$commits" ]] || {
  echo "commit-check: no commits in $base..$head"
  exit 2
}
pkgs=$(readlink -f "$repo/.lake/packages" 2>/dev/null || true)
[[ -d "$pkgs" ]] || {
  echo "commit-check: $repo/.lake/packages missing: build the repository once first"
  exit 2
}
scratch=$(mktemp -d "${TMPDIR:-/tmp}/commit-check.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/pkgs"
cp -a --reflink=auto "$pkgs/." "$scratch/pkgs/"
bad=0
for c in $commits; do
  title=$(git -C "$repo" log -1 --format='%h %s' "$c")
  d="$scratch/tree"
  rm -rf "$d" && mkdir -p "$d/.lake"
  git -C "$repo" archive "$c" | tar -x -C "$d"
  ln -s "$scratch/pkgs" "$d/.lake/packages"
  log="$scratch/$(git -C "$repo" rev-parse --short "$c").log"
  if ! (cd "$d" && "$here/scripts/memguard.sh" lake build >"$log" 2>&1); then
    echo "FAIL  $title: lake build ($(grep -m1 -E '^error' "$log" || tail -1 "$log"))"
    bad=1
    continue
  fi
  if [[ ${#gate[@]} -gt 0 ]] && ! (cd "$d" && "${gate[@]}" >>"$log" 2>&1); then
    echo "FAIL  $title: ${gate[*]} ($(grep -m1 -iE 'fail|error' "$log" || tail -1 "$log"))"
    bad=1
    continue
  fi
  echo "OK    $title"
done
[[ $bad == 0 ]] && echo "COMMIT-CHECK OK" || echo "COMMIT-CHECK FAILED"
exit $bad
