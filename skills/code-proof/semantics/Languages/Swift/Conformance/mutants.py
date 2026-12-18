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

"""Mutants of the Swift slice for `tools/langmutate.py`: each is a deliberate bug in
the interpreter, the library models or the frontend, as (id, file relative to the
repository, old text, new text); `old` must occur exactly once in the file."""

F = "Languages/Swift/Frontend/swift2lhl.py"

# (id, file, old, new)
MUTANTS = [
    # Leading zeros rejected again (`handwritten/leading_zeros.swift`: 077 is decimal).
    ("fe-leading-zero-rejected", F,
     'DEC = re.compile(r"[0-9]+")',
     'DEC = re.compile(r"0|[1-9][0-9]*")'),
    # The for-loop keyword check by substring again, rejecting `for entry in`
    # (`handwritten/for_loop_names.swift`).
    ("fe-for-keyword-substring", F,
     'if head_tok is None or (not head_tok.group(1) and head_tok.group(2) in ("case", "await", "try")):',
     'if any(w in self.src(n).split("in", 1)[0] for w in ("case", "await", "try")):'),
    # The value `()` rejected again (`handwritten/unit_values.swift`).
    ("fe-unit-value-rejected", F,
     '            if t == UNIT and not n.get("elements"):\n                return "(.lit .unit)", UNIT\n',
     ''),
    # Locals of type `()` rejected again (`handwritten/unit_values.swift`: `let u: () = ()`).
    ("fe-unit-local-rejected", F,
     'if not (t in (INT, BOOL, NINT, ARR, SLICE, UNIT) or isinstance(t, tuple)):',
     'if not (t in (INT, BOOL, NINT, ARR, SLICE) or isinstance(t, tuple)):'),
    # `for (x) in` rejected again (`handwritten/paren_patterns.swift`).
    ("fe-for-paren-pattern-rejected", F,
     '        while kind(pat) == "pattern_paren":\n            pat = pat["sub_pattern"]\n        if kind(pat) not in ("pattern_named", "pattern_any"):',
     '        if kind(pat) not in ("pattern_named", "pattern_any"):'),
    # `let (x) =` rejected again (`handwritten/paren_patterns.swift`).
    ("fe-let-paren-pattern-rejected", F,
     '        while kind(pat) in ("pattern_typed", "pattern_paren"):\n            pat = pat["sub_pattern"]\n        if kind(pat) == "pattern_named":',
     '        if kind(pat) == "pattern_typed":\n            pat = pat["sub_pattern"]\n        if kind(pat) == "pattern_named":'),
]
