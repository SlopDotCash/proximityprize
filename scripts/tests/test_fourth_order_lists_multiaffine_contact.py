"""Regression test for the fourth-order multiaffine contact probe.

The exhaustive profile counter `profiles` was overwritten by a later
profile list, so the final completeness check compared a list against
729 and every run ended in AssertionError("incomplete mask run") after
all checks had passed.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/multiaffine_contact.py"


class FourthOrderListsMultiaffineContact(unittest.TestCase):
    def test_probe_completes(self):
        result = subprocess.run(
            [sys.executable, str(PROBE)],
            capture_output=True, text=True, timeout=300,
            cwd=PROBE.parent,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("exhaustive irregular grid: 729 profiles", result.stdout)


if __name__ == "__main__":
    unittest.main()
