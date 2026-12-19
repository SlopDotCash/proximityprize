"""Refuse a malformed supports log to the shifted-pair specialization probe.

A truncated or mistyped ``S`` line crashed with a bare ValueError
traceback, and a prime outside the pinned census (17/97/337) ran the
full support check before the counts check rejected it -- ``p=0``
crashed inside ``pow``. A missing log file tracebacked too.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/shifted-pair-specialization.py"


class ProbeShiftedPairSpecializationArguments(unittest.TestCase):
    def assert_refused(self, log_text):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "supports.log"
            log.write_text(log_text, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(PROBE), str(log)],
                capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
            )
        self.assertNotEqual(result.returncode, 0, log_text)
        self.assertEqual(result.stdout, "", log_text)
        self.assertNotIn("Traceback", result.stderr, log_text)
        self.assertIn("malformed supports line 1", result.stderr, log_text)

    def test_malformed_supports_lines_refused(self):
        for log_text in (
            "S 17\n",
            "S x 2 62 3296 25154 39428\n",
            "S 17 2 62 3296 25154\n",
            "S 17 2 62 3296 25154 39428 2\n",
            "S 0 2 62 3296 25154 39428\n",
            "S 19 2 62 3296 25154 39428\n",
        ):
            with self.subTest(log_text=log_text):
                self.assert_refused(log_text)

    def test_missing_log_refused(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "no-such-supports.log"],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
