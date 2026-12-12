"""An empty exclusion or a malformed source inventory must not silently excuse warnings."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogTests(unittest.TestCase):
    def run_log(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("warning: ArkLib/Foo.lean:1:1: declaration uses sorry\n", encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *args],
                capture_output=True, text=True,
            )

    def test_empty_exclude_substring_is_a_usage_error(self):
        result = self.run_log("--exclude-substring", "")
        self.assertEqual(result.returncode, 2)
        self.assertIn("must not be empty", result.stderr)

    def test_warning_still_fails_without_exclusion(self):
        self.assertEqual(self.run_log().returncode, 1)


class CheckWarningLogInventoryTests(unittest.TestCase):
    def run_checker(self, inventory):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("warning: ArkLib/Foo.lean:1:1: unused variable\n", encoding="utf-8")
            source = Path(directory) / "inventory.json"
            source.write_text(json.dumps(inventory), encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), "--source-inventory", str(source)],
                text=True, capture_output=True,
            )

    def test_listed_file_warning_is_reported(self):
        result = self.run_checker({"files": ["ArkLib/Foo.lean"]})
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Foo.lean", result.stderr)

    def test_malformed_files_value_is_rejected(self):
        # A malformed inventory fails the gate (exit 1, the gate's failure
        # code) with an error naming the inventory, never "No ... found".
        for inventory in (
            {"files": "ArkLib/Foo.lean"}, {"files": []}, {"files": [123]},
            {"files": [""]}, {},
        ):
            with self.subTest(inventory=inventory):
                result = self.run_checker(inventory)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("source inventory", result.stderr)
                self.assertNotIn("No matching warnings found", result.stdout)


if __name__ == "__main__":
    unittest.main()
