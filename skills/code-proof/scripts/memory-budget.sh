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

# Budget arithmetic and read-only cgroup discovery, shared by config.env and memguard.
# No workload is started here. Functions take fixture paths so tests need no real cgroup.

memguard_uint() {
  [[ $1 =~ ^(0|[1-9][0-9]*)$ && ${#1} -le 18 ]]
}

memguard_size_bytes() {
  local value=$1 n factor=1
  case $value in
    *[Kk])
      factor=1024
      value=${value%?}
      ;;
    *[Mm])
      factor=1048576
      value=${value%?}
      ;;
    *[Gg])
      factor=1073741824
      value=${value%?}
      ;;
    *[Tt])
      factor=1099511627776
      value=${value%?}
      ;;
  esac
  memguard_uint "$value" || return 1
  n=$value
  ((n <= 9223372036854775807 / factor)) || return 1
  printf '%s\n' "$((n * factor))"
}

# Print every readable memory limit/current pair from the process's cgroup up to
# its visible mount root (v2 or the v1 memory controller). Include the mount root
# even when the namespace's membership path cannot be mapped below it.
memguard_cgroup_memory() {
  local proc=${1:-/proc} root mount path dir limit current value used controllers
  [[ -r $proc/self/mountinfo && -r $proc/self/cgroup ]] || return 0
  while IFS=$'\t' read -r root mount controllers; do
    root=$(printf '%b' "$root")
    mount=$(printf '%b' "$mount")
    if [[ $controllers == v2 ]]; then
      path=$(awk -F: '$1 == "0" && $2 == "" { print $3; exit }' "$proc/self/cgroup")
      limit=memory.max current=memory.current
    else
      path=$(awk -F: '$2 ~ /(^|,)memory(,|$)/ { print $3; exit }' "$proc/self/cgroup")
      limit=memory.limit_in_bytes current=memory.usage_in_bytes
    fi
    [[ -n $path ]] || continue
    case $root in
      / | /..) dir="$mount$path" ;;
      *)
        case $path in
          "$root") dir=$mount ;;
          "$root"/*) dir="$mount${path#"$root"}" ;;
          *) dir=$mount ;;
        esac
        ;;
    esac
    # Never follow a membership path outside the visible controller mount.
    case /${path#/}/ in */../* | */./*) dir=$mount ;; esac
    while :; do
      if [[ -r $dir/$limit ]]; then
        IFS= read -r value <"$dir/$limit"
        used=0
        [[ ! -r $dir/$current ]] || IFS= read -r used <"$dir/$current"
        printf '%s %s\n' "$value" "$used"
      fi
      [[ $dir == "$mount" ]] && break
      dir=${dir%/*}
      [[ $dir == "$mount" || $dir == "$mount"/* ]] || dir=$mount
    done
  done < <(awk '{for (i=6; i<=NF; i++) if ($i == "-") {
    if ($(i+1) == "cgroup2") print $4 "\t" $5 "\tv2";
    else if ($(i+1) == "cgroup" && $(i+3) ~ /(^|,)memory(,|$)/) print $4 "\t" $5 "\tv1";
    break
  }}' "$proc/self/mountinfo")
}

# Select the minimum of host RAM, the worker's byte budget and all finite cgroup
# limits. cgroup v1's huge unlimited sentinel cannot lower realistic host RAM.
memguard_effective_bytes() {
  local effective=$1 worker=${2:-} limit used
  memguard_uint "$effective" && ((effective > 0)) || return 1
  if [[ -n $worker ]]; then
    memguard_uint "$worker" && ((worker > 0)) || return 1
    ((worker >= effective)) || effective=$worker
  fi
  while read -r limit used; do
    [[ $limit != max ]] || continue
    # The kernel's unlimited v1 sentinel is 19 digits; no host-sized budget
    # accepted above can exceed it. Invalid, shorter values fail closed.
    if [[ $limit =~ ^[1-9][0-9]{18,}$ ]]; then continue; fi
    memguard_uint "$limit" || return 1
    ((limit >= effective)) || effective=$limit
  done
  printf '%s\n' "$effective"
}

# Defaults and explicit overrides share the same validation; no arithmetic is
# performed on unchecked environment strings. An error is reported by preflight
# and rejected by memguard before acquiring a slot or starting any child.
memguard_budget_defaults() {
  local effective=$1 cpus=$2 reserve budget slots threads n cap swap
  MEMGUARD_BUDGET_ERROR=""
  if ! memguard_uint "$effective" || ((effective < 1073741824)); then
    MEMGUARD_BUDGET_ERROR="effective memory budget is missing, invalid or below 1 GiB"
    return 1
  fi
  if ! memguard_uint "$cpus" || ((cpus < 1)); then
    MEMGUARD_BUDGET_ERROR="machine CPU count is invalid"
    return 1
  fi
  MEMGUARD_EFFECTIVE_RAM_GB=$((effective / 1073741824))
  reserve=$((MEMGUARD_EFFECTIVE_RAM_GB / 4 > 16 ? MEMGUARD_EFFECTIVE_RAM_GB / 4 : 16))
  ((reserve <= MEMGUARD_EFFECTIVE_RAM_GB / 2)) || reserve=$((MEMGUARD_EFFECTIVE_RAM_GB / 2))
  MEMGUARD_RESERVE_GB=${MEMGUARD_RESERVE_GB-$reserve}
  MEMGUARD_JOB_GB=${MEMGUARD_JOB_GB-24}
  for n in MEMGUARD_RESERVE_GB MEMGUARD_JOB_GB; do
    memguard_uint "${!n}" || {
      MEMGUARD_BUDGET_ERROR="$n must be a nonnegative decimal integer"
      return 1
    }
  done
  ((MEMGUARD_JOB_GB > 0 && MEMGUARD_RESERVE_GB < MEMGUARD_EFFECTIVE_RAM_GB)) || {
    MEMGUARD_BUDGET_ERROR="MEMGUARD_JOB_GB must be positive and MEMGUARD_RESERVE_GB below effective RAM"
    return 1
  }
  budget=$((MEMGUARD_EFFECTIVE_RAM_GB - MEMGUARD_RESERVE_GB))
  MEMGUARD_BUDGET_BYTES=$((budget * 1073741824))
  slots=$((budget / MEMGUARD_JOB_GB))
  ((slots <= cpus / 4)) || slots=$((cpus / 4))
  ((slots >= 1)) || slots=1
  MEMGUARD_SLOTS=${MEMGUARD_SLOTS-$slots}
  if ! memguard_uint "$MEMGUARD_SLOTS" || ((MEMGUARD_SLOTS < 1 || MEMGUARD_SLOTS > budget)); then
    MEMGUARD_BUDGET_ERROR="MEMGUARD_SLOTS must be positive and no greater than the usable GiB budget ($budget)"
    return 1
  fi
  MEMGUARD_MAX=${MEMGUARD_MAX-$((budget / MEMGUARD_SLOTS))G}
  threads=$((cpus / MEMGUARD_SLOTS))
  ((threads >= 1)) || threads=1
  MEMGUARD_THREADS=${MEMGUARD_THREADS-$threads}
  MEMGUARD_SWAP_MAX=${MEMGUARD_SWAP_MAX-0}
  MEMGUARD_MIN_AVAILABLE_GB=${MEMGUARD_MIN_AVAILABLE_GB-$((budget / MEMGUARD_SLOTS < 16 ? budget / MEMGUARD_SLOTS : 16))}
  for n in MEMGUARD_THREADS MEMGUARD_MIN_AVAILABLE_GB; do
    memguard_uint "${!n}" || {
      MEMGUARD_BUDGET_ERROR="$n must be a nonnegative decimal integer"
      return 1
    }
  done
  if ((MEMGUARD_THREADS < 1 || MEMGUARD_MIN_AVAILABLE_GB > MEMGUARD_EFFECTIVE_RAM_GB)); then
    MEMGUARD_BUDGET_ERROR="threads must be positive and minimum available memory no greater than effective RAM"
    return 1
  fi
  if [[ ${LEAN_NUM_THREADS+x} ]] && { ! memguard_uint "$LEAN_NUM_THREADS" || ((LEAN_NUM_THREADS < 1)); }; then
    MEMGUARD_BUDGET_ERROR="LEAN_NUM_THREADS must be a positive decimal integer"
    return 1
  fi
  if ! cap=$(memguard_size_bytes "$MEMGUARD_MAX") || ((cap < 1)); then
    MEMGUARD_BUDGET_ERROR="MEMGUARD_MAX must be a positive byte count or integer K/M/G/T size"
    return 1
  fi
  swap=$(memguard_size_bytes "$MEMGUARD_SWAP_MAX") || {
    MEMGUARD_BUDGET_ERROR="MEMGUARD_SWAP_MAX must be a nonnegative byte count or integer K/M/G/T size"
    return 1
  }
  if ((cap > MEMGUARD_BUDGET_BYTES / MEMGUARD_SLOTS)); then
    MEMGUARD_BUDGET_ERROR="MEMGUARD_SLOTS x MEMGUARD_MAX exceeds effective RAM minus reserve (${budget} GiB); lower slots or cap"
    return 1
  fi
  # Swap is an independent kernel limit, not additional RAM admission capacity.
  : "$swap"
  return 0
}

# Every slot gets the same static share, including per-command overrides. Other
# slots may also use -m, so none may repeatedly spend their unused configured cap
# or the division remainder. Larger jobs need fewer configured slots instead.
memguard_validate_cap() {
  local requested
  [[ -z ${MEMGUARD_BUDGET_ERROR:-} ]] || return 1
  requested=$(memguard_size_bytes "$1") && ((requested > 0)) || return 1
  ((requested <= MEMGUARD_BUDGET_BYTES / MEMGUARD_SLOTS))
}

# Host MemAvailable can overstate container headroom. Bound it by the effective
# budget and each finite ancestor's limit minus current usage. This is admission
# evidence, not a replacement for the guard backend's hard per-job containment.
memguard_available_gb() {
  local available=$1 effective=$2 limit used headroom
  memguard_uint "$available" && memguard_uint "$effective" || return 1
  ((available <= effective)) || available=$effective
  while read -r limit used; do
    [[ $limit != max ]] || continue
    if [[ $limit =~ ^[1-9][0-9]{18,}$ ]]; then continue; fi
    memguard_uint "$limit" && memguard_uint "$used" || return 1
    headroom=$((limit > used ? limit - used : 0))
    ((available <= headroom)) || available=$headroom
  done
  printf '%s\n' "$((available / 1073741824))"
}
