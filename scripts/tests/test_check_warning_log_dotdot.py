"""A ``..`` segment in a warning-log path must not slip past the budget.

Only ``.`` segments were normalised, so a warning for
``ArkLib/../ArkLib/Tests/Foo.lean`` matched neither the
``ArkLib/Tests/`` prefix nor the source inventory entry
``ArkLib/Foo.lean`` spelled with a ``..``, and the gate reported "No
matching warnings found" with a real warning in the log. A ``..`` in the
message prose after the location must not cancel the file segment either.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class DotDotTests(unittest.TestCase):
    def run_checker(self, log_text, *args):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(log_text, encoding="utf-8")
            resolved = []
            for arg in args:
                if arg.startswith("{inventory:"):
                    inventory = Path(directory) / "inventory.json"
                    inventory.write_text(
                        json.dumps({"files": [arg[len("{inventory:"):-1]]}),
                        encoding="utf-8")
                    resolved.append(str(inventory))
                else:
                    resolved.append(arg)
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *resolved],
                capture_output=True, text=True)

    def test_dotdot_log_path_matches_plain_prefix(self):
        result = self.run_checker(
            "warning: ArkLib/../ArkLib/Tests/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/Tests/")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_dotdot_inventory_entry_matches(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:1:1: unused variable\n",
            "--source-inventory", "{inventory:ArkLib/Data/../Foo.lean}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_dotdot_in_message_prose_keeps_the_warning(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:1:1: see a/../b for details\n",
            "--source-inventory", "{inventory:ArkLib/Foo.lean}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_climbing_out_of_the_tree_still_matches_nothing(self):
        result = self.run_checker(
            "warning: ../ArkLib/Tests/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/Tests/")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
