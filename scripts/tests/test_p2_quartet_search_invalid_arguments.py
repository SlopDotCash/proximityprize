"""p2 quartet search probe invalid-argument validation.

Non-numeric (or wrongly counted) arguments used to die with a ValueError /
IndexError traceback instead of a usage message.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_mca_eighth/quartet_search.py"


class P2QuartetSearchInvalidArguments(unittest.TestCase):
    def test_invalid_arguments_refused_with_usage(self):
        for args in [('x', '1', '1', '1', '1', 'f.json'), (),
                     ('16', '2', '1', '1', '1', 'f.json'),
                     ('16', '3', '1', '3', '2', 'f.json')]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                    cwd=PROBE.parent,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("usage:", result.stderr.lower())
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
