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

/-
  The rely-guarantee logic for `LHLConc` (`concurrency/RG.md`): the triple
  defined on the interleaving semantics, its rules as theorems, recursive
  procedures through contract tables, and the closed-system theorem
  `Triple.cholds` that ends every proof of a program.
-/
import LHLConc.RG.Assn
import LHLConc.RG.Triple
import LHLConc.RG.Rules
import LHLConc.RG.Par
import LHLConc.RG.Call
import LHLConc.RG.Arrays
import LHLConc.RG.Tactic
