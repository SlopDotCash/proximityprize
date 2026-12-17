"""A ``./`` spelling in a prefix or inventory must not excuse warnings.

The checker strips leading ``./`` from the warning path in the log (the
spelling a repo-root build produces), so a ``--path-prefix ./ArkLib/`` or
an inventory entry ``./ArkLib/Foo.lean`` could never match the stripped
path: the gate reported "No matching warnings found" with a real warning
in the log.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogDotPrefixTests(unittest.TestCase):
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
                        json.dumps({"files": ["./ArkLib/Foo.lean"]}),
                        encoding="utf-8",
                    )
                    resolved.append(str(inventory))
                elif arg == "{dot_inventory}":
                    inventory = Path(directory) / "inventory.json"
                    inventory.write_text(
                        json.dumps({"files": ["./"]}), encoding="utf-8"
                    )
                    resolved.append(str(inventory))
                else:
                    resolved.append(arg)
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *resolved],
                capture_output=True,
                text=True,
            )

    def test_dot_slash_path_prefix_still_matches(self):
        for prefix in ("./ArkLib/", "././ArkLib/"):
            with self.subTest(prefix=prefix):
                result = self.run_checker("--path-prefix", prefix)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("ArkLib/Foo.lean", result.stderr)

    def test_dot_slash_inventory_entry_still_matches(self):
        result = self.run_checker("--source-inventory", "{inventory}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Foo.lean", result.stderr)

    def test_dot_slash_only_inventory_entry_is_malformed(self):
        result = self.run_checker("--source-inventory", "{dot_inventory}")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("source inventory", result.stderr)
        self.assertNotIn("No matching warnings found", result.stdout)

    def test_unrelated_dot_slash_prefix_still_passes(self):
        result = self.run_checker("--path-prefix", "./Other/")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
