"""--jobs/--timeout read plain decimal digits only.

The option type was a bare ``int()``, which also reads ``4_0`` (as 40),
``+4``, surrounding whitespace and non-ASCII digits. A mistyped
``--jobs 4_0`` therefore ran forty compilations in parallel instead of
being refused, and ``--timeout 3_600`` silently meant an hour.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "audit-changed-modules.py"


class IntegerSpellingTests(unittest.TestCase):
    def run_audit(self, *args: str) -> subprocess.CompletedProcess:
        # Run outside any repository: argument parsing happens first, so
        # a refused spelling never reaches the git-root lookup, and an
        # accepted one fails there instead.
        with tempfile.TemporaryDirectory() as tmp:
            return subprocess.run(
                [sys.executable, str(SCRIPT), "HEAD", *args],
                cwd=tmp, capture_output=True, text=True,
                env={**os.environ, "GIT_CEILING_DIRECTORIES": tmp})

    def test_non_plain_spellings_are_refused(self):
        for args in (("--jobs", "4_0"), ("--timeout", "3_600"),
                     ("--jobs", "+4"), ("--jobs", " 4"),
                     ("--timeout", "60 "), ("--jobs", "٤"),
                     ("--timeout", "-1")):
            with self.subTest(args=args):
                result = self.run_audit(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("plain decimal", result.stderr)

    def test_plain_spellings_are_accepted(self):
        for args in (("--jobs", "4"), ("--timeout", "3600")):
            with self.subTest(args=args):
                result = self.run_audit(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("cannot find the repository root",
                              result.stderr)


if __name__ == "__main__":
    unittest.main()
