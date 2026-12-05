"""A malformed source inventory must not silently pass the warning budget."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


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
        for inventory in ({"files": "ArkLib/Foo.lean"}, {"files": []}, {"files": [123]}, {}):
            with self.subTest(inventory=inventory):
                result = self.run_checker(inventory)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("source inventory", result.stderr)


if __name__ == "__main__":
    unittest.main()
