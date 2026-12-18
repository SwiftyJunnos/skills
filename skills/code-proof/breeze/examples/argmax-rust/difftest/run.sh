#!/usr/bin/env bash
# Native-run check for argmax.rs: the encoding (Run.lean) against the Rust
# function (driver.rs, built with rustc, overflow and bounds checks on) on
# cases.txt. Exit 0: every input agreed; 1: some disagreed; 2: rustc is missing, a build
# broke or some input failed to run (see bin/difftest-compare).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
command -v rustc >/dev/null || { echo "difftest argmax.rs: NOT RUN (no rustc)"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
rustc --edition 2021 -C debug-assertions=on -o "$tmp/driver" "$here/driver.rs" 2>"$tmp/err" \
  || { cat "$tmp/err"; exit 2; }
"$tmp/driver" "$here/cases.txt" > "$tmp/native" 2>/dev/null   # a crash leaves lines missing: failed to run
(cd "$here/../../../lean" && DIFFTEST_CASES="$here/cases.txt" lake env lean "$here/Run.lean") > "$tmp/lean" || exit 2
sed 's/ | spec:.*//' "$tmp/lean" > "$tmp/lean.cmp"
total=$(grep -vc '^#' "$here/cases.txt")
"$here/../../../bin/difftest-compare" argmax.rs "$tmp/native" "$tmp/lean.cmp" "$total" \
  "native faults observable: panics, overflow, bounds"
