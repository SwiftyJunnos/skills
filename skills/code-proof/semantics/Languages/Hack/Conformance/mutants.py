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

"""Mutants of the Hack slice for `tools/langmutate.py`: each is a deliberate bug in
the interpreter, the library models or the frontend, as (id, file relative to the
repository, old text, new text); `old` must occur exactly once in the file."""

F = "Languages/Hack/Frontend/hack2lhl.py"

# (id, file, old, new)
MUTANTS = [
    # The literal and argument bound loosened from 64 to 64000: only a rejection
    # program can show it (`reject/vec_65_items.hack`, a vec literal of 65
    # elements, is then accepted instead of rejected for its reason).
    ("fe-item-bound-loose", F,
     "MAX_ITEMS = 64            # elements of a vec or tuple literal, arguments of a call",
     "MAX_ITEMS = 64000         # elements of a vec or tuple literal, arguments of a call"),
    # DIVERGENCES.md: the raw `if "<?" in text` check rejected `<?` in comments and
    # strings. Restoring it is killed by `handwritten/lexical.hack`
    # (`open_tag_ok`, `<?` in a comment and a string: unexpected-reject).
    ("open-tag-substring", F, "    text = src.decode(\"ascii\")\n    check_brackets(text)",
     "    text = src.decode(\"ascii\")\n    if \"<?\" in text:\n        rej(\"a <?hh header or markup (the slice's files are .hack files without one)\")\n    check_brackets(text)"),
]
