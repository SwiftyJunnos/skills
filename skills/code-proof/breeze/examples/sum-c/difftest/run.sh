#!/usr/bin/env bash
# Native-run check for sum.c: the encoding (Run.lean) against the C function
# (driver.c) on cases.txt. Built as breeze_replay.py builds C -- -O0 -ftrapv --
# plus ASan and UBSan when the compiler has them; otherwise -O0 -ftrapv only,
# and the output says so. Exit 0: every input agreed; 1: some disagreed; 2: a
# build broke or some input failed to run (see bin/difftest-compare); 3: not
# checkable here (no ASan: the out-of-range read is silent without it).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean_pkg=$here/../../../lean
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
echo 'int main(void){return 0;}' > "$tmp/t.c"
san="-fsanitize=address,undefined -fno-sanitize-recover=all"
# shellcheck disable=SC2086
if ! cc $san "$tmp/t.c" -o "$tmp/t" 2>/dev/null || ! "$tmp/t" 2>/dev/null; then
  san=""; echo "difftest sum.c: sanitizers unavailable; built with -O0 -ftrapv only"
  # The bug this example shows is an out-of-range read, which C only reports
  # under ASan: without it the native side reads past the array silently.
  echo "difftest sum.c: not checkable here (the fault needs ASan to be observed)"
  exit 3
fi
# shellcheck disable=SC2086
cc -g -O0 -ftrapv $san -o "$tmp/driver" "$here/driver.c" "$here/../sum.c" || exit 2
# The driver prints `[a] => ` before the call. A launch failure or a crash
# elsewhere leaves no such line: that input is omitted, i.e. failed to run.
# Output cut at `=> ` with a nonzero exit is a fault of the source: FAULT.
: > "$tmp/native"
while IFS= read -r line; do
  # shellcheck disable=SC2086
  out=$("$tmp/driver" $line 2>/dev/null); rc=$?
  if [[ $rc -eq 0 && $out == *'] => '?* && $out != *$'\n'* ]]; then echo "$out" >> "$tmp/native"
  elif [[ $rc -ne 0 && $rc -ne 126 && $rc -ne 127 && $out == '['*'] => ' ]]; then
    echo "${out}FAULT" >> "$tmp/native"
  fi
done < <(grep -v '^#' "$here/cases.txt")
(cd "$lean_pkg" && DIFFTEST_CASES="$here/cases.txt" lake env lean "$here/Run.lean") > "$tmp/lean" || exit 2
sed 's/ | spec:.*//' "$tmp/lean" > "$tmp/lean.cmp"
total=$(grep -vc '^#' "$here/cases.txt")
"$here/../../../bin/difftest-compare" sum.c "$tmp/native" "$tmp/lean.cmp" "$total" \
  "sanitizers: ${san:-none}"
