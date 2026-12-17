"""transfer identities census probe invalid-argument validation.

Non-numeric (or wrongly counted) arguments used to die with a ValueError /
IndexError traceback instead of a usage message.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/census.py"


class TransferIdentitiesCensusInvalidArguments(unittest.TestCase):
    def test_invalid_arguments_refused_with_usage(self):
        for args in [('x', '1', '1', '1'), (), ('1', '1', '1', '1', '1', '1', '1'), ('1', '1', '1', '1', '-1'), ('1', '1', '1', '1', '1', '0')]:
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
