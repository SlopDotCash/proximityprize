"""A ``.``-only prefix or inventory entry must not pass the warning gate.

``--path-prefix .`` never matches the ``./``-stripped warning path, so the
gate reported "No matching warnings found" with a real warning in the log;
``--path-prefix ./`` instead normalised to the empty prefix and matched
everything. An inventory entry of ``.`` likewise matched no file (the
``./`` spelling was already refused as malformed).
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogDotOnlyTests(unittest.TestCase):
    def run_checker(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: unused variable\n",
                encoding="utf-8",
            )
            resolved = []
            for arg in args:
                if arg == "{inventory}":
                    inventory = Path(directory) / "inventory.json"
                    inventory.write_text(
                        json.dumps({"files": ["."]}), encoding="utf-8")
                    resolved.append(str(inventory))
                else:
                    resolved.append(arg)
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *resolved],
                capture_output=True,
                text=True,
            )

    def test_dot_only_path_prefix_is_refused(self):
        for prefix in (".", "./", "././"):
            with self.subTest(prefix=prefix):
                result = self.run_checker("--path-prefix", prefix)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertNotIn("No matching warnings found", result.stdout)

    def test_dot_only_inventory_entry_is_malformed(self):
        result = self.run_checker("--source-inventory", "{inventory}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("source inventory", result.stderr)
        self.assertNotIn("No matching warnings found", result.stdout)


if __name__ == "__main__":
    unittest.main()
