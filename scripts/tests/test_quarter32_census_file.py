"""Census-file handling for the quarter-32 affine survivor verifier.

A missing census file, a blank-line-only file, and a malformed layout
line all died with tracebacks (FileNotFoundError / AssertionError /
ValueError) instead of a clean refusal naming the census file.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/verify_quarter_32_affine_survivors.py"


class Quarter32CensusFile(unittest.TestCase):
    def assert_refused(self, path, *flags):
        result = subprocess.run(
            [sys.executable, *flags, str(PROBE), str(path)],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"path={path}")
        self.assertEqual(result.stdout, "", f"path={path}")
        self.assertNotIn("Traceback", result.stderr, f"path={path}")

    def test_no_empty_certificate_under_optimization(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "empty.txt"
            path.write_text("")
            for flag in ("-O", "-OO"):
                self.assert_refused(path, flag)

    def test_missing_and_malformed_census_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as directory:
            blank = Path(directory) / "blank.txt"
            blank.write_text("\n")
            bad = Path(directory) / "bad.txt"
            bad.write_text("layout x\n")
            for path in (Path(directory) / "absent.txt", blank, bad):
                with self.subTest(path=path.name):
                    self.assert_refused(path)


if __name__ == "__main__":
    unittest.main()
