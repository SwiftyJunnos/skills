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

# Run one heavy command under the machine's shared budget: wait for one of MEMGUARD_SLOTS
# slots (shared by every agent on the machine), refuse to start when available memory is low,
# limit Lean's threads to MEMGUARD_THREADS, and cap the job's memory with a systemd user scope.
# Without a usable cgroup-v2 memory backend, stop rather than run uncapped.
# Usage: memguard.sh [-m CAP] COMMAND [ARGS...]     (CAP: e.g. 40G; default MEMGUARD_MAX)
#        memguard.sh --probe                     (tiny backend test; no slot or workload)
# A kill at the cap is a result to record (LOG.md), not something to retry unchanged.
# A memguard.sh inside a guarded job (check.sh calling it per step) runs directly: the outer
# job already holds a slot and a cap, and waiting for a second slot could deadlock.
# Threads: Lake reads LEAN_NUM_THREADS (how many modules it builds at once); the lean binary
# ignores it and takes -j, so scripts that run `lean` directly pass -j "$MEMGUARD_THREADS".
# Runs under bash 3.2 (macOS /bin/bash); locks with flock(1) or, without it, perl's flock.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck source=../config.env
source "$here/config.env"
usage="usage: memguard.sh [-m CAP] COMMAND [ARGS...] | memguard.sh --probe"

scope_unit() { printf 'code-proof-memguard-%s-%s.scope' "$$" "$RANDOM"; }
# config.env sources memory-budget.sh: use its size grammar for validation and properties.

probe_backend() {
  local out unit rc memory_probe=33554432 # 32 MiB
  local remedy='Use a Linux host with a working systemd user session and delegated cgroup v2 memory/swap controls; rerun memguard.sh --probe from that session. Do not run heavy commands uncapped.'
  if ! command -v systemd-run >/dev/null; then
    printf 'systemd-run not found. %s\n' "$remedy"
    return 75
  fi
  if ! command -v timeout >/dev/null; then
    printf 'timeout not found (needed to bound the probe). Install coreutils or use a host that has it.\n'
    return 75
  fi
  unit=$(scope_unit)
  # Only the fixed tiny marker can run here. Bound scope creation too (the bus can hang).
  out=$(timeout -k 1s 4s systemd-run --user --scope --quiet --unit="$unit" \
    -p MemoryMax="$memory_probe" -p MemorySwapMax=0 -- \
    /bin/sh "$here/scripts/memguard-scope.sh" "$unit" /proc/self/cgroup /sys/fs/cgroup probe "$memory_probe" 0 </dev/null 2>&1)
  rc=$?
  if [[ $rc == 0 && $out == memguard-capped-probe-ok ]]; then
    printf 'verified capped systemd user scope (probe: 32 MiB, swap disabled)\n'
    return 0
  fi
  case $rc in
    124 | 137) out='timed out starting or checking the scope' ;;
    0) out='scope returned without the verified cap marker' ;;
  esac
  printf 'systemd user scope unavailable (probe exit %s: %s). %s\n' "$rc" "${out:-no diagnostic}" "$remedy"
  return 75
}

if [[ $# -eq 1 && $1 == --probe ]]; then
  if [[ -n "$MEMGUARD_BUDGET_ERROR" ]]; then
    echo "memguard: STOP invalid memory budget: $MEMGUARD_BUDGET_ERROR" >&2
    exit 75
  fi
  probe_backend
  exit $?
fi
cap="$MEMGUARD_MAX"
if [[ "${1:-}" == -m ]]; then
  [[ $# -ge 2 ]] || {
    echo "$usage"
    exit 2
  }
  cap="$2"
  shift 2
fi
[[ "${1:-}" == -- ]] && shift
[[ $# -gt 0 ]] || {
  echo "$usage"
  exit 2
}
# An outer guard already owns admission and containment; do not reacquire a slot.
[[ -n "${MEMGUARD_HELD:-}" ]] && exec "$@"
if [[ -n "$MEMGUARD_BUDGET_ERROR" ]]; then
  echo "memguard: STOP invalid memory budget: $MEMGUARD_BUDGET_ERROR" >&2
  exit 75
fi
if ! memguard_validate_cap "$cap"; then
  echo "memguard: STOP cap '$cap' is invalid or exceeds effective RAM minus reserve with $MEMGUARD_SLOTS configured slots; lower cap or slots" >&2
  exit 75
fi
# Normalize both properties to bytes: systemd rejects lowercase size suffixes.
if ! memory_bound=$(memguard_size_bytes "$cap") || [[ $memory_bound == 0 ]]; then
  printf 'memguard: STOP: invalid memory cap %q; use a positive whole byte count or an integer with K/M/G/T suffix (either case), without leading zeros.\n' "$cap" >&2
  exit 75
fi
if ! swap_bound=$(memguard_size_bytes "$MEMGUARD_SWAP_MAX"); then
  printf 'memguard: STOP: invalid swap cap %q; use a nonnegative whole byte count or an integer with K/M/G/T suffix (either case), without leading zeros.\n' "$MEMGUARD_SWAP_MAX" >&2
  exit 75
fi
if ! probe_out=$(probe_backend); then
  printf 'memguard: STOP: %s\n' "$probe_out" >&2
  exit 75
fi

avail_gb() {
  local host_available
  if [[ -r /proc/meminfo ]]; then
    host_available=$(awk '/MemAvailable/ {printf "%.0f\n", $2 * 1024}' /proc/meminfo)
  else # macOS: free + inactive + speculative pages
    host_available=$(vm_stat | awk -v ps="$(pagesize)" '/Pages (free|inactive|speculative)/ {gsub("\\.","",$NF); s+=$NF} END {printf "%.0f\n", s * ps}')
  fi
  memguard_cgroup_memory /proc | memguard_available_gb "$host_available" "$((MEMGUARD_EFFECTIVE_RAM_GB * 1073741824))"
}

# Non-blocking exclusive lock on descriptor 9. The lock belongs to the open file, which the job
# inherits through exec, so the slot is released exactly when the job (and anything still
# holding descriptor 9) ends; a dead holder's slot is free again with no cleanup.
if command -v flock >/dev/null; then
  lock9() { flock -n 9; }
else
  lock9() { perl -e 'use Fcntl ":flock"; open(my $f, ">&=", 9) or exit 2; flock($f, LOCK_EX | LOCK_NB) or exit 1'; }
fi

holders() {
  local f line pid
  for f in "$MEMGUARD_LOCK_DIR"/slot-*.lock; do
    [[ -s "$f" ]] || continue
    IFS= read -r line <"$f"
    pid=${line#pid }
    pid=${pid%% *}
    if kill -0 "$pid" 2>/dev/null; then
      printf '  %s: %s\n' "$(basename "$f" .lock)" "$line"
    else # the job exited, but something it started (a daemon) still holds descriptor 9
      printf '  %s: %s (pid gone: a process it started still holds the slot; lsof %s)\n' "$(basename "$f" .lock)" "$line" "$f"
    fi
  done
}

mkdir -p "$MEMGUARD_LOCK_DIR"
slot=""
start=$(date +%s)
next_report=$start
while :; do
  for i in $(seq 1 "$MEMGUARD_SLOTS"); do
    f="$MEMGUARD_LOCK_DIR/slot-$i.lock"
    exec 9>>"$f" # append: opening must not erase the holder's line
    if lock9; then
      slot=$i
      : >"$f"
      echo "pid $$ since $(date '+%H:%M:%S') in $PWD: $*" >&9
      break 2
    fi
    exec 9>&-
  done
  now=$(date +%s)
  if ((now >= next_report)); then
    echo "memguard: all $MEMGUARD_SLOTS slots busy, waited $((now - start))s: $*" >&2
    holders >&2
    next_report=$((now + 60))
  fi
  sleep 5
done
export MEMGUARD_HELD=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$MEMGUARD_THREADS}" MEMGUARD_THREADS
waited=$(($(date +%s) - start))

if ! a=$(avail_gb); then
  echo "memguard: STOP cannot read valid host/cgroup available memory: $*" >&2
  exit 75
fi
if [[ "$a" -lt "$MEMGUARD_MIN_AVAILABLE_GB" ]]; then
  echo "memguard: refusing to start, ${a} GB available < ${MEMGUARD_MIN_AVAILABLE_GB} GB: $*" >&2
  exit 75
fi
echo "memguard: slot $slot/$MEMGUARD_SLOTS after ${waited}s, $LEAN_NUM_THREADS Lean threads, requested cap $cap: $*" >&2
# Not exec: a job killed at the cap otherwise vanishes with a bare 137/143 and an empty log.
# TERM/INT/HUP sent to memguard alone are forwarded; stdin is passed through explicitly
# (a background job's stdin is /dev/null otherwise). The in-scope check execs the workload
# only after confirming the scope's own limits are no greater than the requested byte bounds.
t0=$(date +%s)
unit=$(scope_unit)
exec 3<&0
systemd-run --user --scope --quiet --unit="$unit" -p MemoryMax="$memory_bound" -p MemorySwapMax="$swap_bound" -- \
  /bin/sh "$here/scripts/memguard-scope.sh" "$unit" /proc/self/cgroup /sys/fs/cgroup run "$memory_bound" "$swap_bound" "$@" <&3 3<&- &
job=$!
exec 3<&-
trap 'kill -TERM "$job" 2>/dev/null' TERM INT HUP
wait "$job"
rc=$?
while kill -0 "$job" 2>/dev/null; do # wait returned early for a trapped signal
  wait "$job"
  rc=$?
done
el=$(($(date +%s) - t0))
case $rc in
  137) echo "memguard: KILLED (SIGKILL) after ${el}s, most likely at the memory cap $cap (cgroup OOM; journalctl --user -n 20 or dmesg shows it). Record it in LOG.md; rerun with a larger -m (above the default per-slot share this needs fewer slots, e.g. MEMGUARD_SLOTS=1 memguard.sh -m ...), fewer threads (LEAN_NUM_THREADS), or split the module: $*" >&2 ;;
  143) echo "memguard: TERMINATED (SIGTERM) after ${el}s. Either the job hit the memory cap $cap (systemd stops an OOM-killed scope with SIGTERM; journalctl --user -n 20 or dmesg shows 'Memory cgroup out of memory'), or a timeout or an outer cgroup (an admission wrapper, a systemd scope) stopped it. For the cap: rerun with a larger -m (above the default per-slot share this needs fewer slots, e.g. MEMGUARD_SLOTS=1 memguard.sh -m ...), fewer threads (LEAN_NUM_THREADS), or split the module: $*" >&2 ;;
esac
exit $rc
