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

public import Core.Interp

/-!
# The Cpp library entries of the slice

The library function a translated C++20 program in the first slice calls is
`std::abort()` / `abort()` (`<cstdlib>`): it ends the program abnormally
(SIGABRT on the pinned target), the outcome `EXC abort`. Every other key is
outside the slice: the frontend never emits one, so reaching it is `stuck`.
-/

@[expose] public section

namespace CppLib
open Cxx

/-- The library table of translated Cpp programs (`.lib "cpp::abort" []`). -/
def lib : Lib := fun f args =>
  match f, args with
  | "cpp::abort", [] => throw (.fault "abort")
  | _, _ => throw (.stuck s!"no Cpp library function {f}")

end CppLib
