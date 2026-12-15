"""A colon in an inventoried file name must not excuse its warnings.

The inventory match split the warning line at its first colon, truncating a
path like ``ArkLib/Foo:Bar.lean`` to ``ArkLib/Foo``, which is not in the
inventory -- so the warning budget passed with a real warning in the log.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).parents[1] / "check-warning-log.py"


class CheckWarningLogColonPathTests(unittest.TestCase):
    def run_checker(self, log_text, files):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(log_text, encoding="utf-8")
            inventory = Path(directory) / "inventory.json"
            inventory.write_text(json.dumps({"files": files}), encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log),
                 "--source-inventory", str(inventory)],
                capture_output=True, text=True)

    def test_colon_in_inventoried_filename_is_reported(self):
        result = self.run_checker(
            "warning: ArkLib/Foo:Bar.lean:1:1: unused variable\n",
            ["ArkLib/Foo:Bar.lean"])
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Foo:Bar.lean", result.stderr)

    def test_uninventoried_colon_path_still_passes(self):
        result = self.run_checker(
            "warning: ArkLib/Foo:Bar.lean:1:1: unused variable\n",
            ["ArkLib/Other.lean"])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("No matching warnings found.", result.stdout)

    def test_uninventoried_colon_name_starting_with_inventoried_file_passes(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:Bar.lean:1:1: unused variable\n",
            ["ArkLib/Foo.lean"])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("No matching warnings found.", result.stdout)

    def test_colon_name_reported_when_itself_inventoried(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:Bar.lean:1:1: unused variable\n",
            ["ArkLib/Foo.lean", "ArkLib/Foo.lean:Bar.lean"])
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_plain_inventoried_path_still_reported(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:1:1: unused variable\n",
            ["ArkLib/Foo.lean"])
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
