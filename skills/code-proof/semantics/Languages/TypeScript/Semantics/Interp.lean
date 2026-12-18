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

public import JavaScript.Semantics.Interp

/-!
# The TypeScript slice's semantics: JavaScript's, after type erasure

TypeScript's run-time behaviour is that of the JavaScript tsc emits; with the
pinned settings (`../oracle.toml`: target ES2022, CommonJS, no down-levelling) and
the slice's constructs (`../Frontend/FEATURES.md`: no enums, namespaces,
parameter properties, decorators or other constructs that emit code), the emitted
program is the source with its types erased. So this module defines nothing new:
a translated TypeScript program is a `Js.Program` (`ts2lhl.py` translates tsc's
emitted JavaScript through the JavaScript frontend), run by `Js.run`
(`Languages/JavaScript/Semantics/Interp.lean`). What TypeScript adds is static:
only programs the pinned tsc accepts under `--strict` are translated, and each
parameter's TypeScript type bounds its signature (`Func.sig`), which `Js.run`
checks on a call from outside.
-/

@[expose] public section

namespace Ts

/-- A translated TypeScript program. -/
abbrev Program := Js.Program

/-- Run `f` on `args`: `Js.run`, signature check included. -/
abbrev run := Js.run

end Ts
