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
# Library-table helpers

The pieces every language's library table (`Lib`) uses: the `stuck` outcome of a
call the table does not model, and the structural split of a library key at
`::` (`splitName`), so that proofs can evaluate a table's dispatch.
-/

@[expose] public section

namespace CxxLib
open Cxx

def stuck {α} (f : String) (args : List Val) : M α :=
  throw (.stuck s!"{f}: unexpected arguments {repr args}")

/-- `f.splitOn "::"`, by structural recursion so that proofs can evaluate a
library call's dispatch (`String.splitOn` is well-founded recursion, which
the kernel does not unfold). It agrees with `f.splitOn "::"` on every key
a language's library dispatches on. -/
def splitName (f : String) : List String := (go f.toList []).map String.ofList
where
  go : List Char → List Char → List (List Char)
    | [], acc => [acc.reverse]
    | ':' :: ':' :: cs, acc => acc.reverse :: go cs []
    | c :: cs, acc => go cs (c :: acc)

end CxxLib
