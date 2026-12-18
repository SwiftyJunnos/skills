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

public import C.Lib.Std
meta import C.Lib.Std

/-! Unit tests of the compiler builtins `__builtin_clz*` and `__builtin_ctz*`
(`CLib.clz`, `CLib.ctz`), each against the pinned clang 21.1.0
(`Languages/C/oracle.toml`): a value from all three builds, or `none` where
the sanitized build reports undefined behaviour (measured,
`Conformance/handwritten/builtins.c`). -/

@[expose] public section

namespace CTests.Bits
open Cxx CLib

-- __builtin_clz (unsigned int)
#guard clz .u32 1 == some 31
#guard clz .u32 0x80000000 == some 0
#guard clz .u32 0xffffffff == some 0
#guard clz .u32 0x00010000 == some 15
-- __builtin_clzl, __builtin_clzll (unsigned long, unsigned long long)
#guard clz .u64 1 == some 63
#guard clz .u64 0x100000000 == some 31
#guard clz .u64 0xffffffffffffffff == some 0
-- zero: undefined ("passing zero to __builtin_clz(), which is not a valid argument")
#guard clz .u32 0 == none
#guard clz .u64 0 == none
-- __builtin_ctz*
#guard ctz 1 == some 0
#guard ctz 8 == some 3
#guard ctz 0x80000000 == some 31
#guard ctz 0x8000000000000000 == some 63
#guard ctz 0xfffffffffffffff0 == some 4
#guard ctz 0 == none

end CTests.Bits
