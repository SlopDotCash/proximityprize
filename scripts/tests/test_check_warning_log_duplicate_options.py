"""Repeated scalar warning-gate options must not silently override.

``--source-inventory`` and ``--label`` used plain argparse ``store``
(last-wins), so ``--source-inventory reviewed.json --source-inventory
other.json`` gated on the second inventory and dropped the first without
a word, and a repeated ``--label`` relabelled the budget. The repeatable
``--path-prefix``/``--exclude-substring`` options stay repeatable.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogDuplicateOptionTests(unittest.TestCase):
    def run_checker(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: unused variable\n",
                encoding="utf-8",
            )
            inventory = Path(directory) / "inventory.json"
            inventory.write_text(
                '{"files": ["ArkLib/Foo.lean"]}', encoding="utf-8"
            )
            resolved = [
                str(inventory) if arg == "{inventory}" else arg for arg in args
            ]
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *resolved],
                capture_output=True,
                text=True,
            )

    def test_duplicate_source_inventory_is_refused(self):
        result = self.run_checker(
            "--source-inventory", "{inventory}",
            "--source-inventory", "{inventory}",
        )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_duplicate_label_is_refused(self):
        result = self.run_checker("--label", "first", "--label=second")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_single_and_repeatable_options_still_parse(self):
        self.assertEqual(
            self.run_checker("--source-inventory", "{inventory}").returncode, 1
        )
        self.assertEqual(self.run_checker("--label", "sorry warnings").returncode, 1)
        self.assertEqual(
            self.run_checker(
                "--path-prefix", "ArkLib/", "--path-prefix", "Other/",
                "--exclude-substring", "unused",
            ).returncode,
            0,
        )


if __name__ == "__main__":
    unittest.main()
