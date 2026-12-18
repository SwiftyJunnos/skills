#!/usr/bin/env python3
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

"""Mutation testing of the Python slice: `tools/langmutate.py --lang Python`, with
the mutants of `Languages/Python/Conformance/mutants.py` (interpreter and
frontend) and the settings of `Languages/Python/Conformance/oracle/hooks.py`.

    pymutate.py [--only ID] [--jobs N] PROGRAM.py ...

One JSON line per mutant and a summary; exit 1 if a mutant survives or does not
apply. Standard library only.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import langmutate  # noqa: E402

if __name__ == "__main__":
    langmutate.main(["--lang", "Python", *sys.argv[1:]])
