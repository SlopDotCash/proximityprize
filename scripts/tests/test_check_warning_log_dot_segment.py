"""A ``.`` segment inside a warning-log prefix or inventory entry must match.

Only leading ``./`` spellings were normalised, so ``--path-prefix
ArkLib/./`` (or a trailing ``ArkLib/.``) and an inventory entry
``ArkLib/./Foo.lean`` could never match the warning path and the gate
reported "No matching warnings found" with a real warning in the log.
A log path carrying the same spelling escaped a plain prefix too.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class DotSegmentTests(unittest.TestCase):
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

    def test_dot_segment_prefix_matches(self):
        for prefix in ("ArkLib/./", "ArkLib/.", "ArkLib//", ".//ArkLib/."):
            with self.subTest(prefix=prefix):
                result = self.run_checker(
                    "warning: ArkLib/Foo.lean:1:1: unused variable\n",
                    "--path-prefix", prefix)
                self.assertEqual(result.returncode, 1,
                                 result.stdout + result.stderr)

    def test_directory_prefix_does_not_match_a_sibling(self):
        result = self.run_checker(
            "warning: ArkLibrary/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/.")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_dot_segment_inventory_entry_matches(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:1:1: unused variable\n",
            "--source-inventory", "{inventory:ArkLib/./Foo.lean}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_dot_segment_log_path_matches_plain_prefix(self):
        result = self.run_checker(
            "warning: ArkLib/./Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
