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

"""Optional: the trusted suite for <Lang> (delete this file if there is none).
`suite.py --run-oracle --jobs N`: the oracle passes the selected tests of the
fetched corpus (`corpora/manifest.toml`; a `{"layer": ...}` line), the closed
programs extracted from them are judged by `langdriver.run_programs(paths,
"<Lang>", jobs)` and printed as verdict JSON lines; exit 1 on a failing verdict.
Without the fetched corpus: one `{"layer": "skipped", ...}` line, exit 0."""

import sys

sys.exit("TODO: suite.py for <Lang>")
