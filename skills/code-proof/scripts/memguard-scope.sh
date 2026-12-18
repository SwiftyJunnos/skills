#!/bin/sh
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

# Internal memguard entry point. systemd-run moves this process into the scope before exec.
# Require the requested unit's own memory controls; an ancestor's cap does not suffice.
unit=$1 cgroup_file=$2 cgroup_root=$3 mode=$4 memory_bound=$5 swap_bound=$6
shift 6
scope_is_capped() {
  [ -r "$cgroup_file" ] || return 1
  while IFS=: read -r hierarchy controllers path; do
    [ "$hierarchy" = 0 ] || continue
    [ -z "$controllers" ] || continue
    [ "${path##*/}" = "$unit" ] || break
    dir=$cgroup_root$path
    IFS= read -r memory 2>/dev/null <"$dir/memory.max" || break
    # Swapless kernels omit this control. Only absence may stand for a zero bound;
    # an existing (even dangling) control must be readable and numerically bounded.
    if [ -e "$dir/memory.swap.max" ] || [ -L "$dir/memory.swap.max" ]; then
      [ -r "$dir/memory.swap.max" ] || break
      IFS= read -r swap 2>/dev/null <"$dir/memory.swap.max" || break
    else
      [ "$swap_bound" = 0 ] || break
      swap=0
    fi
    case $memory in '' | *[!0-9]*) break ;; esac
    case $swap in '' | *[!0-9]*) break ;; esac
    # Numeric test errors (unrepresentable kernel values) also fail closed.
    [ "$memory" -gt 0 ] 2>/dev/null || break
    [ "$memory" -le "$memory_bound" ] 2>/dev/null || break
    [ "$swap" -le "$swap_bound" ] 2>/dev/null || break
    [ "$mode" != probe ] || [ "$memory" = "$memory_bound" ] || break
    return 0
  done <"$cgroup_file"
  return 1
}
if ! scope_is_capped; then
  if [ "$mode" = probe ]; then
    printf '%s\n' 'no verified memory cap in the new systemd user scope' >&2
  else
    printf 'memguard: STOP: no verified memory cap in the new systemd user scope (required memory <= %s bytes, swap <= %s bytes). Use a Linux host with a working systemd user session and delegated cgroup v2 memory/swap controls.\n' "$memory_bound" "$swap_bound" >&2
  fi
  exit 75
fi
if [ "$mode" = probe ]; then
  printf '%s\n' 'memguard-capped-probe-ok'
else
  exec "$@"
fi
