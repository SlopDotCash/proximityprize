"""transfer norms scan16 probe argument validation.

The probe requires LO HI DEGREES OUTNAME, but it loaded
char0_pencils16.json (and imported the probe common module) before
indexing sys.argv, so a missing argument died with a
FileNotFoundError/IndexError traceback instead of a usage message,
and an extra argument was silently ignored.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_norms/scan16.py"


class TransferNormsScan16Arguments(unittest.TestCase):
    def test_wrong_argument_count_refused_with_usage(self):
        cases = [(), ("33",), ("33", "6000", "2,3"), ("33", "6000", "2,3", "out.json", "extra")]
        for args in cases:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                    cwd=PROBE.parent,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("usage: scan16.py LO HI DEGREES OUTNAME", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
