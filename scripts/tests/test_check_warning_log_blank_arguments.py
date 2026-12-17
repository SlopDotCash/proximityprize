"""Blank warning-gate arguments must not pass or excuse the budget.

A whitespace-padded ``--path-prefix`` (" ArkLib/") never matches the
stripped warning path, so the gate reported "No matching warnings
found" with a real warning in the log. A whitespace-only
``--exclude-substring`` (" ") matches the space in every warning line
and excuses them all. Both are the blank spelling of the empty
argument the gate already refuses.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogBlankArgumentsTests(unittest.TestCase):
    def run_checker(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: unused variable\n",
                encoding="utf-8",
            )
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *args],
                capture_output=True,
                text=True,
            )

    def test_padded_or_blank_path_prefix_is_refused(self):
        for prefix in (" ArkLib/", "ArkLib/ ", " ", "\t"):
            with self.subTest(prefix=prefix):
                result = self.run_checker("--path-prefix", prefix)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertNotIn("No matching warnings found", result.stdout)

    def test_whitespace_only_exclude_substring_is_refused(self):
        for substr in (" ", "  ", "\t"):
            with self.subTest(substr=substr):
                result = self.run_checker("--exclude-substring", substr)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertNotIn("No matching warnings found", result.stdout)

    def test_visible_arguments_still_work(self):
        reported = self.run_checker("--path-prefix", "ArkLib/")
        self.assertEqual(reported.returncode, 1,
                         reported.stdout + reported.stderr)
        excused = self.run_checker("--exclude-substring", " unused ")
        self.assertEqual(excused.returncode, 0,
                         excused.stdout + excused.stderr)


if __name__ == "__main__":
    unittest.main()
