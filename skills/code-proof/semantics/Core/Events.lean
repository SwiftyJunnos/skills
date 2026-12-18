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

public import Core.Env

/-!
# The ghost event trace

A designated environment call (`slice.json` `environment`, `"event": true`) is
recorded in `St.events` with its arguments and result, by `callEnv`. Nothing
else writes the trace, and nothing in the interpreter, the library models or
an environment function reads it, so dropping it changes no outcome
(`Proofs.Erasure.erasure_run`).
-/

@[expose] public section

namespace CxxLib
open Cxx

/-- The environment `fns` with its calls of a key in `designated` recorded: on
return with the result, on an abrupt end with `none`. -/
def traced (designated : List String) (fns : String → EnvFn) : Env := { fns, designated }

end CxxLib
