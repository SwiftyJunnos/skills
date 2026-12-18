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

"""Mutants of the <Lang> slice for `tools/langmutate.py`: each is a deliberate bug
in the interpreter, the library models or the frontend, as (id, file relative to
the repository, old text, new text); `old` must occur exactly once in the file.
Every rule the corpus exercises gets at least one; each must be killed."""

I = "Languages/TODO/Semantics/Interp.lean"
F = "Languages/TODO/Frontend/TODO2lhl.py"

# (id, file, old, new)
MUTANTS: list[tuple[str, str, str, str]] = [
    # ("add-is-sub", I, "pure (.int (x + y))", "pure (.int (x - y))"),
]
