"""Input validation for the sponsor Paley rank-count checker.

A missing/non-executable rank binary trace-backed from subprocess,
and --receipts paths were only read after the expensive transform
checks, so a missing or repeated receipt file was discovered late.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/check_sponsor_paley_rank_counts.py"


class SponsorPaleyRankInputs(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120,
                                cwd=PROBE.parent)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_inputs_refused_before_checking(self):
        with tempfile.TemporaryDirectory() as directory:
            plain = Path(directory) / "not-a-binary"
            plain.write_text("x")
            receipt = Path(directory) / "receipt.txt"
            receipt.write_text("x\n")
            alias = Path(directory) / "alias.txt"
            alias.hardlink_to(receipt)
            exe = Path(directory) / "executable"
            exe.write_text("#!/bin/sh\nexit 1\n")
            exe.chmod(0o755)
            for args in [(str(Path(directory) / "absent"),),
                         (str(plain),),
                         (directory,),
                         (str(exe), "--receipts", str(receipt),
                          str(Path(directory) / "absent.txt")),
                         (str(exe), "--receipts", str(receipt), str(alias)),
                         (str(exe), "--receipts", str(receipt), str(receipt))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
