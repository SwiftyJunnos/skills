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

"""Pinned compiler and content-addressed compiler-libs helper builds."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
PIN_FILE = HERE.parent / 'oracle.toml'
PIN = tomllib.loads(PIN_FILE.read_text())
def root():
    # <root>/bin/ocamlopt
    found = shutil.which('ocamlopt')
    default = str(Path(found).parent.parent) if found else ''
    r = os.environ.get('LEANSEM_OCAML') or default
    if not r:
        raise RuntimeError('no ocamlopt on PATH: set LEANSEM_OCAML to the OCaml installation root')
    return Path(r).resolve()

ROOT = root()
CACHE = ROOT / 'lhl-cache'

def env():
    return {k: v.replace('<root>', str(ROOT)) for k, v in PIN['env'].items()}

def compiler(args, cwd, timeout=60):
    return subprocess.run([str(ROOT / 'bin/ocamlopt'), *args], cwd=cwd, env=env(),
                          capture_output=True, text=True, timeout=timeout)

def version():
    r = compiler(['-version'], HERE)
    if r.returncode or r.stdout.strip() != PIN['version']:
        raise RuntimeError('OCaml compiler is not the pin')
    r = compiler(['-config'], HERE)
    config = dict(line.split(': ', 1) for line in r.stdout.splitlines() if ': ' in line)
    if r.returncode or any(config.get(k) != v for k, v in PIN['config'].items()):
        raise RuntimeError('OCaml target/config is not the pin')
    return PIN['version']

def helper():
    source = HERE / 'dump.ml'
    key = hashlib.sha256(source.read_bytes() + version().encode()).hexdigest()
    exe = CACHE / ('dump-' + key)
    if not exe.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=CACHE) as d:
            p = Path(d)
            (p / 'dump.ml').write_bytes(source.read_bytes())
            r = compiler(['-warn-error', '+8', '-I', '+compiler-libs', 'ocamlcommon.cmxa', 'dump.ml', '-o', 'dump'], d)
            if r.returncode:
                raise RuntimeError('compiler-libs helper build failed:\n' + r.stderr)
            os.replace(p / 'dump', exe)
    return str(exe)

def run_helper(*args):
    r = subprocess.run([helper(), *map(str, args)], env=env(), capture_output=True,
                       text=True, timeout=60)
    if r.returncode:
        raise RuntimeError('compiler-libs helper failed:\n' + r.stderr)
    return r.stdout

def dump(cmt, src):
    return run_helper(cmt, src)

def instrument(src, out, opaque=(), lib=False):
    """The oracle's depth-counted copy of src, a binary Parsetree written to out;
    `opaque`: functions translated as opaque raises (dump.ml instrument)."""
    run_helper('--instrument', src, out, *opaque, *(['--lib'] if lib else []))
