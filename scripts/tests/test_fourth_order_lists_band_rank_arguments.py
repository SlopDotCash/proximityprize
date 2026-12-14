"""Argument validation for the fourth-order band rank probe.

Only --small is defined, but any other argument (including a
typo'd --smal, or extra arguments beside --small) was ignored:
the full verification ran, or the small controls ran, as if the
requested run had happened."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/band_rank.py"


class BandRankArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('--bogus',), ('--smal',), ('--small', 'extra'), ('--small', '--small')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
