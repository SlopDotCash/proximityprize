import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogBackslashPathTests(unittest.TestCase):
    def run_checker(self, log_text, *args):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(log_text, encoding="utf-8")
            resolved = []
            for arg in args:
                if arg == "{inventory}":
                    inventory = Path(directory) / "inventory.json"
                    inventory.write_text(
                        json.dumps({"files": ["ArkLib/Foo.lean"]}),
                        encoding="utf-8",
                    )
                    resolved.append(str(inventory))
                else:
                    resolved.append(arg)
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *resolved],
                capture_output=True,
                text=True,
            )

    def test_backslash_warning_matches_prefix(self):
        result = self.run_checker(
            "warning: ArkLib\\Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_backslash_warning_matches_inventory(self):
        result = self.run_checker(
            "warning: ArkLib\\Foo.lean:1:1: unused variable\n",
            "--source-inventory", "{inventory}",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_backslash_prefix_matches_forward_slash_warning(self):
        result = self.run_checker(
            "warning: ArkLib/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib\\",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
