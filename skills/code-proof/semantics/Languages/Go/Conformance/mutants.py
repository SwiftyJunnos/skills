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

"""Mutants of the Go slice for `tools/langmutate.py`: each is a deliberate bug in
the interpreter (`Semantics/Interp.lean`), as (id, file relative to the
repository, old text, new text); `old` must occur exactly once in the file."""

I = "Languages/Go/Semantics/Interp.lean"

# (id, file, old, new)
MUTANTS = [
    # Fuel bounds only the recursion depth: nested loops run fuel^k iterations
    # (`handwritten/limits.go`, nestN [1000]: a Lean timeout).
    ("fuel-per-depth", I, "def tick : M Unit := charge 1", "def tick : M Unit := pure ()"),
    # Slice operations cost a step per element: `handwritten/limits.go`,
    # lenSum [10000], FUEL against gc's value.
    ("chunk-1", I, "def chunk : Nat := 64", "def chunk : Nat := 1"),
]
