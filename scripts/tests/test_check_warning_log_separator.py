"""A tab or extra space after "warning:" must not hide a warning.

The severity separator is capture whitespace: a build log re-emitted
through a tool that converts the separator to a tab or pads it with a
second space otherwise fails the "warning: " prefix check, so the gate
reported "No matching warnings found" with a real warning in the log.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogSeparatorTests(unittest.TestCase):
    def run_checker(self, log_text, *args):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(log_text, encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *args],
                capture_output=True,
                text=True,
            )

    def test_tab_separator_warning_is_reported(self):
        result = self.run_checker(
            "warning:\tArkLib/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_double_space_separator_warning_is_reported(self):
        result = self.run_checker(
            "warning:  ArkLib/Foo.lean:1:1: unused variable\n",
            "--path-prefix", "ArkLib/",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_space_tab_separator_warning_is_reported(self):
        result = self.run_checker(
            "warning: \tArkLib/Foo.lean:1:1: unused variable\n",
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def test_prose_mentioning_a_warning_stays_unmatched(self):
        result = self.run_checker(
            "note: warning: ArkLib/Foo.lean:1:1: unused variable\n",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_indented_warning_stays_unmatched(self):
        result = self.run_checker(
            "  warning: ArkLib/Foo.lean:1:1: unused variable\n",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
