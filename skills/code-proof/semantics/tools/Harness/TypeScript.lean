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

public import TypeScript.Semantics.Interp
public import Harness.JavaScript
meta import TypeScript.Semantics.Interp
meta import Harness.JavaScript

/-! Canonical rendering of TypeScript outcomes: JavaScript's (the oracle runs tsc's
emitted JavaScript with `Languages/JavaScript/Conformance/oracle/oracle.cjs`).
Test harness only: not part of the semantics. -/

@[expose] public section

namespace Harness.TypeScript
open Js

def outcome : Except Abrupt Obj → String := Harness.JavaScript.outcome

#guard outcome (.ok (.arr [.arr [.num 0], .null])) == "OK [[0],null]"

end Harness.TypeScript
