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

"""Pinned OTP tools. All subprocesses have a timeout, fresh cwd/HOME and env."""
from __future__ import annotations
import functools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
PIN_FILE = HERE.parent / 'oracle.toml'
PIN = tomllib.loads(PIN_FILE.read_text())
TIMEOUT = 60

def prefix():
    # <prefix>/bin/erl
    found = shutil.which('erl')
    default = str(Path(found).parent.parent) if found else ''
    p = os.environ.get('LEANSEM_ERLANG') or default
    if not p:
        raise RuntimeError('no erl on PATH: set LEANSEM_ERLANG to the OTP installation prefix')
    return Path(p).resolve()

def env(home):
    e = {k: v for k, v in PIN['env'].items() if v != '<unset>'}
    e['HOME'] = str(home)
    e['PATH'] = str(prefix() / 'bin') + ':/usr/bin:/bin'
    return e

def invoke(tool, args, *, cwd=None, timeout=TIMEOUT):
    with tempfile.TemporaryDirectory(prefix='lhl-otp-') as d:
        h = Path(d) / 'home'
        h.mkdir()
        cmd = [str(prefix() / 'bin' / tool)]
        if tool == 'erl':
            cmd += ['-noshell', '-noinput'] + PIN['flags']
        return subprocess.run(cmd + list(map(str, args)), env=env(h), cwd=cwd or d,
                              capture_output=True, text=True, encoding='utf-8',
                              errors='strict', timeout=timeout)

@functools.lru_cache(maxsize=None)
def identity_at(root):
    patch = (Path(root) / 'lib/erlang/releases/29/OTP_VERSION').read_text().strip()
    r = invoke('erl', ['-eval', 'io:put_chars(json:encode([erlang:system_info(version), erlang:system_info(emu_flavor), erlang:system_info(system_architecture), erlang:system_info(wordsize)])), halt().'])
    if r.returncode:
        raise RuntimeError('ERROR toolchain not the pin: ' + r.stderr)
    actual = json.loads(r.stdout)
    actual[0] = ''.join(map(chr, actual[0]))
    actual[2] = ''.join(map(chr, actual[2]))
    if patch != PIN['version'] or actual != [PIN['erts'], PIN['emu_flavor'], PIN['target'], PIN['wordsize']]:
        raise RuntimeError(f'ERROR toolchain not the pin: {patch} {actual}')
    return [patch, actual]

def identity():
    return identity_at(str(prefix()))

def script(mode, src=None, out=None):
    identity()
    args = [HERE / 'erl2json.escript', mode]
    if src is not None:
        args.append(Path(src).resolve())
    if out is not None:
        args.append(Path(out).resolve())
    r = invoke('escript', args)
    if r.returncode:
        raise RuntimeError(f'erl2json internal failure (exit {r.returncode}): {r.stderr}')
    return json.loads(r.stdout)

def stdlib_src(mod):
    """The installed (pinned) source of an OTP stdlib module, for --link."""
    hits = sorted((prefix() / 'lib/erlang/lib').glob('stdlib-*/src/' + mod + '.erl'))
    if len(hits) != 1: raise RuntimeError(f'stdlib source of {mod} not found uniquely')
    return hits[0]
