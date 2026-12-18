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

"""The features test at the path `lang_gates` (`ci/check.sh`) looks for: Python's
is `tools/pyfeatures_test.py`, run under the pinned interpreter
(`$LEANSEM_PYTHON`, default `python3`), whose `ast` it classifies. Exit 0 = the
classification is complete and every rejection program is rejected for its reason."""

import os
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.exit(subprocess.run([os.environ.get("LEANSEM_PYTHON", "python3"),
                         os.path.join(REPO, "tools", "pyfeatures_test.py"), *sys.argv[1:]]).returncode)
