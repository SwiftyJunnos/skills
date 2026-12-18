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

"""Mutants of the Kotlin slice for `tools/langmutate.py`: each is a deliberate bug in
the interpreter, the library models or the frontend, as (id, file relative to the
repository, old text, new text); `old` must occur exactly once in the file."""

F = "Languages/Kotlin/Frontend/kt2lhl.py"
I = "Languages/Kotlin/Semantics/Interp.lean"

# (id, file, old, new)
MUTANTS = [
    # `x == null` on a non-nullable Int/Long/Boolean/List rejected again
    # (`handwritten/null_compare.kt`).
    ("fe-eq-null-non-nullable-rejected", F,
     "            if other not in (NINT, NLONG, NULL, INT, LONG, BOOL, LIST):",
     "            if other not in (NINT, NLONG, NULL):"),
    # A Boolean or a list compared with null gets the interpreter stuck
    # (`handwritten/null_compare.kt`: boolNull, listNull).
    ("sameval-bool-list-null-stuck", I,
     "  | .null, .bool _ | .bool _, .null | .null, .list _ _ | .list _ _, .null => pure false\n",
     ""),
]
