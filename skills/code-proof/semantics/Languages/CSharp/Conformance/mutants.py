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

"""Mutants of the C# slice for `tools/langmutate.py`: each is a deliberate bug in
the interpreter, the library models or the frontend, as (id, file relative to the
repository, old text, new text); `old` must occur exactly once in the file."""

A = "Languages/CSharp/Frontend/cs2lhl/Analyser.cs"

# (id, file, old, new)
MUTANTS = [
    # Nested tuple targets of a deconstruction rejected again
    # (`handwritten/nested_deconstruction.cs`).
    ("fe-nested-deconstruction-rejected", A,
     "      if (el is ITupleOperation inner) {",
     "      if (el is ITupleOperation inner && false) {"),
    # A nested level deconstructed before its temporary is assigned: the
    # interpreter reads the temporary unassigned (`handwritten/nested_deconstruction.cs`).
    ("fe-nested-deconstruction-order", A,
     '    return nested.Count == 0 ? head : $"(.block [{head}, {string.Join(", ", nested)}])";',
     '    return nested.Count == 0 ? head : $"(.block [{string.Join(", ", nested)}, {head}])";'),
]
