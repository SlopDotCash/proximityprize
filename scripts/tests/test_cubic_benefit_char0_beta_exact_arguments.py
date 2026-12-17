"""Argument validation for the cubic-benefit beta exact probe.

With no argument the probe searched for its primes and then
tracebacked iterating None; a bogus argument tracebacked in
json.loads; extra arguments were dropped; and a misshapen
configuration tracebacked inside the reconstruction."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/beta_exact.py"


class BetaExactArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(), ('bogus',), ('[]', 'extra'), ('[]',), ('[[[0],[1]]]',), ('[[[0,0],[1],[2]]]',), ('[[[32],[1],[2]]]',), ('[[[0],[0],[2]]]',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
