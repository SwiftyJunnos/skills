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

# The human's status command: seconds, no Lean. Prints the progress summary (status.py
# --no-lean: survey, translated, open decisions, the last probe), the heavy jobs running
# (memguard slots: what and since when), and the last lines of LOG.md.
# Usage: status.sh [PROJECT_DIR] [N]     (default .code-proof/flight; pre-rename .antony/flight or .lhl; last 5 log lines)
# Exit with status.py's result; the optional log appendix never determines success.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck source=../config.env
source "$here/config.env"
dir="${1:-.code-proof/flight}"
if [[ -z "${1:-}" && ! -d "$dir" ]]; then # a project from before the renames
  if [[ -d .antony/flight ]]; then
    dir=.antony/flight
  elif [[ -d .lhl ]]; then
    dir=.lhl
  fi
fi
n="${2:-5}"
python3 "$here/scripts/status.py" "$dir" --no-lean
status_rc=$?
echo "running (memguard slots):"
busy=0
for f in "$MEMGUARD_LOCK_DIR"/slot-*.lock; do
  [[ -s "$f" ]] || continue
  # A slot file keeps its last holder's line; it is busy only while the lock is held.
  if perl -e 'use Fcntl ":flock"; open(my $f, "<", $ARGV[0]) or exit 0; exit(flock($f, LOCK_EX | LOCK_NB) ? 1 : 0)' "$f"; then
    printf '  %s: %s\n' "$(basename "$f" .lock)" "$(head -1 "$f")"
    busy=1
  fi
done
[[ $busy == 1 ]] || echo "  nothing"
echo "log (last $n, $dir/LOG.md):"
if ! tail -n "$n" "$dir/LOG.md" 2>/dev/null | sed 's/^/  /'; then
  echo "  optional log unavailable (missing, unreadable or invalid line count)"
fi
exit "$status_rc"
