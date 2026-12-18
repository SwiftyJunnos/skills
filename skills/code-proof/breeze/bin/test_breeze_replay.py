#!/usr/bin/env python3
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

"""Check breeze_replay dispatch and outcome aggregation without compilers."""

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import breeze_replay
from breeze_replay import Outcome


class ReplayTests(unittest.TestCase):
    def test_replay_wp_c_uses_sequential_recipe(self) -> None:
        with (
            patch.object(breeze_replay, "replay_c_concurrent") as conc,
            patch.object(breeze_replay.shutil, "which", return_value=None),
        ):
            outcome, _ = breeze_replay.replay_c(Path("."), "replay_wp.c")
        conc.assert_not_called()
        self.assertEqual(outcome, Outcome.NOT_RUN)

    def test_replay_sc_c_uses_concurrent_recipe(self) -> None:
        with patch.object(
            breeze_replay, "replay_c_concurrent", return_value=(Outcome.NOT_RUN, "")
        ) as conc:
            breeze_replay.replay_c(Path("."), "replay_sc.c")
        conc.assert_called_once()

    def aggregate(self, outcomes: list[Outcome]) -> int:
        names = ["replay.py", "replay_wp.py", "replay_sc.py"][: len(outcomes)]
        it = iter(outcomes)
        with tempfile.TemporaryDirectory() as tmp:
            for n in names:
                (Path(tmp) / n).write_text("")
            with (
                patch.dict(breeze_replay.RUNNERS, {".py": lambda d, n: (next(it), "")}),
                patch("sys.argv", ["breeze-replay", tmp]),
                patch("builtins.print"),
            ):
                return breeze_replay.main()

    def test_error_not_hidden_by_not_reproduced(self) -> None:
        self.assertEqual(
            self.aggregate([Outcome.NOT_REPRODUCED, Outcome.ERROR]), Outcome.ERROR.value
        )

    def test_precedence(self) -> None:
        self.assertEqual(
            self.aggregate([Outcome.ERROR, Outcome.REPRODUCED]), Outcome.REPRODUCED.value
        )
        self.assertEqual(
            self.aggregate([Outcome.NOT_REPRODUCED, Outcome.NOT_RUN]), Outcome.NOT_RUN.value
        )
        self.assertEqual(self.aggregate([Outcome.NOT_RUN, Outcome.ERROR]), Outcome.ERROR.value)
        self.assertEqual(self.aggregate([Outcome.NOT_REPRODUCED]), Outcome.NOT_REPRODUCED.value)


if __name__ == "__main__":
    unittest.main()
