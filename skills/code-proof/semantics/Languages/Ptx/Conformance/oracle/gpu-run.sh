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

# Run the PTX conformance programs on a GPU and compare them with the interpreter.
#
#   Languages/Ptx/Conformance/oracle/gpu-run.sh [--host HOST] [--oracle-only] [NAME]
#
# From the repository root. Without --host, on this machine's GPU 0; with --host, on
# HOST's GPU 0 over ssh (HOST needs only the NVIDIA driver and python3: the programs and
# oracle.py are copied there, run in a fresh directory and removed). The results go to
# Languages/Ptx/Conformance/results/NAME.json (default NAME: <target>-<UTC date>, e.g.
# sm_80-20261106), with the checkout's revision added; then difftest.py compares them
# with the interpreter and writes its report to results/NAME.difftest.txt (skipped with
# --oracle-only, e.g. on a GPU host without Lean; run difftest.py --results later).
# Exit status: difftest's (0 only if no program diverged, lacked a result or was stale).
#
# Never run by CI (CI has no GPU; ci/check.sh runs the interpreter side only). The
# oracle's environment is oracle.toml's `env`, nothing inherited.
set -euo pipefail

host="" oracle_only=0 name=""
while [[ $# -gt 0 ]]; do
  case $1 in
    --host) host=$2; shift 2 ;;
    --oracle-only) oracle_only=1; shift ;;
    -h|--help) sed -n '2,16p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) name=$1; shift ;;
  esac
done
[[ -f lakefile.toml && -d Languages/Ptx ]] || { echo "run from the repository root" >&2; exit 2; }

conf=Languages/Ptx/Conformance
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/b/oracle" "$stage/b/handwritten"
cp $conf/oracle/oracle.py $conf/oracle/spec.py "$stage/b/oracle/"
cp $conf/handwritten/*.ptx "$stage/b/handwritten/"
tar czf "$stage/b.tgz" -C "$stage/b" .

# Unpack the bundle (stdin) in a fresh directory, run the oracle, print the results JSON.
remote='set -euo pipefail
d=$(mktemp -d); trap "rm -rf \"$d\"" EXIT
tar xzf - -C "$d"; cd "$d"
env -i PATH=/usr/local/bin:/usr/bin:/bin LC_ALL=C CUDA_VISIBLE_DEVICES=0 CUDA_MODULE_LOADING=EAGER \
  python3 oracle/oracle.py --out results.json handwritten/*.ptx
cat results.json'

if [[ -n $host ]]; then
  ssh "$host" "bash -c '$(printf %s "$remote" | sed "s/'/'\\\\''/g")'" < "$stage/b.tgz" > "$stage/results.json"
else
  bash -c "$remote" < "$stage/b.tgz" > "$stage/results.json"
fi

rev=$(git rev-parse HEAD)
[[ -z $(git status --porcelain -- $conf ":!$conf/results") ]] || rev="$rev+uncommitted"
out=$(python3 - "$stage/results.json" "$rev" "$name" "$conf/results" <<'EOF'
import datetime, json, os, sys
path, rev, name, outdir = sys.argv[1:]
r = json.load(open(path))
now = datetime.datetime.now(datetime.timezone.utc)
r["revision"], r["date"] = rev, now.strftime("%Y-%m-%dT%H:%MZ")
name = name or f"{r['target']}-{now:%Y%m%d}"
os.makedirs(outdir, exist_ok=True)
out = os.path.join(outdir, name + ".json")
with open(out, "w") as f:
    json.dump(r, f, indent=1)
    f.write("\n")
print(out)
EOF
)
echo "results: $out" >&2
[[ $oracle_only == 1 ]] && exit 0

lake build Harness >&2
status=0
python3 $conf/difftest.py --results "$out" | tee "${out%.json}.difftest.txt" || status=$?
echo "report: ${out%.json}.difftest.txt" >&2
exit $status
