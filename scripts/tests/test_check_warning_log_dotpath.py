#!/usr/bin/env python3
"""A `./`-prefixed warning path must not slip past the warning budget.

Lean prints paths as it was invoked; a log captured with `./ArkLib/...`
paths matched neither `--path-prefix ArkLib/Tests/` nor the source
inventory, so the gate reported "No matching warnings found" with real
warnings in the log.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class WarningLogDotPathTests(unittest.TestCase):
    def run_checker(self, log_text: str, *args: str):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_text(log_text, encoding="utf-8")
            inventory = Path(tmp) / "inventory.json"
            inventory.write_text(json.dumps({"files": ["ArkLib/Foo.lean"]}),
                                 encoding="utf-8")
            args = [str(inventory) if a == "{inventory}" else a for a in args]
            return subprocess.run([sys.executable, str(SCRIPT), str(log), *args],
                                  capture_output=True, text=True)

    def test_dot_prefixed_path_matches_prefix(self):
        result = self.run_checker(
            "warning: ./ArkLib/Tests/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/Tests/")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_dot_prefixed_path_matches_inventory(self):
        result = self.run_checker(
            "warning: ./ArkLib/Foo.lean:1:1: unused variable\n",
            "--source-inventory", "{inventory}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_other_dot_prefixed_path_still_ignored(self):
        result = self.run_checker(
            "warning: ./ArkLib/Data/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/Tests/")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
