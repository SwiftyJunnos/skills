#!/usr/bin/env bash
# Native-run check for max3.py: the encoding (Run.lean) against the Python
# function (driver.py) on cases.txt. Python runs as is. Exit 0: all agreed;
# 1: some disagreed; 2: some failed to run (see bin/difftest-compare).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 "$here/driver.py" > "$tmp/native" 2>/dev/null   # a crash leaves lines missing: failed to run
(cd "$here/../../../lean" && DIFFTEST_CASES="$here/cases.txt" lake env lean "$here/Run.lean") > "$tmp/lean" || exit 2
sed 's/ | spec:.*//' "$tmp/lean" > "$tmp/lean.cmp"
total=$(grep -vc '^#' "$here/cases.txt")
"$here/../../../bin/difftest-compare" max3.py "$tmp/native" "$tmp/lean.cmp" "$total" \
  "native faults observable: Python exceptions only"
