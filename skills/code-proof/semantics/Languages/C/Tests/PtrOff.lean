-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import C.Semantics.Run
meta import C.Semantics.Run

/-! Unit tests of a walked pointer's offset into its array (`CLib.ptrOff`,
C17 6.5.6p8: from the first element to one past the last), against the
pinned clang 21.1.0 (`Conformance/handwritten/pointer_index.c` `fill_at`,
sanitized build: `&a[4]` of an `int[4]` is defined, `&a[5]` and `&a[-1]`
are reported). -/

@[expose] public section

namespace CTests.PtrOff
open CLib

#guard ptrOff 4 0 == some 0
#guard ptrOff 4 3 == some 3
#guard ptrOff 4 4 == some 4
#guard ptrOff 4 5 == none
#guard ptrOff 4 (-1) == none
#guard ptrOff 1 1 == some 1
#guard ptrOff 1 2 == none

end CTests.PtrOff
