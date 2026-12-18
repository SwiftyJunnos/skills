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

# Append one event to a project's LOG.md with the real time (never a typed one).
# Usage: log.sh PROJECT_DIR KIND TEXT...
#   KIND  start | milestone | finding | divergence | checkpoint | decision | blocked | end
set -euo pipefail
dir="${1:?usage: log.sh PROJECT_DIR KIND TEXT...}"
kind="${2:?kind}"
shift 2
case "$kind" in
  start | milestone | finding | divergence | checkpoint | decision | blocked | end) ;;
  *)
    echo "log.sh: unknown kind '$kind'; usage: log.sh PROJECT_DIR KIND TEXT..., KIND one of: start milestone finding divergence checkpoint decision blocked end"
    exit 2
    ;;
esac
[[ $# -gt 0 ]] || {
  echo "log.sh: no text"
  exit 2
}
echo "$(date '+%Y-%m-%d %H:%M') [$kind] $*" >>"$dir/LOG.md"
tail -1 "$dir/LOG.md"
