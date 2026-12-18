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

# shellcheck shell=bash
# Sourced by preflight.sh, cdb-oracle-pin.sh and a project's check.sh: the folder under
# semantics/Languages/ that C++ sources go to.
#
# cxx_lang SEMANTICS_DIR   prints Cpp, the C++20 slice (frontend cpp2lhl.py, driven like C's:
#                          the pinned clang++ and flags of Languages/Cpp/oracle.toml)
cxx_lang() {
  echo Cpp
}
