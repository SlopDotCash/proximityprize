"""cw_enum argument validation.

Out-of-domain values used to certify an empty enumeration: ``--max 0``
never entered the loop yet printed "DONE orbits=0 candidates=0", an
``--s`` with 2**s >= n constrained a variable outside the labelling, and
a composite ``--p`` (or p not 1 mod n, previously only an assert) made
the rank test meaningless.  Validation runs before the pysat import, so
these cases need no python-sat.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fewhead_circle_walk/cw_enum.py"
BASE = ("16", "3", "3", "3", "3")


class CwEnumArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [BASE + ("--max", "0"), BASE + ("--max", "-5"),
                     BASE + ("--s", "4"), BASE + ("--s", "-1"),
                     BASE + ("--p", "2013265920"),
                     BASE + ("--p", "65"), BASE + ("--p", "101"),
                     ("24", "3", "3", "3", "3"),
                     ("16", "0", "0", "0", "0"),
                     ("16", "3", "0", "3", "3"),
                     ("16", "3", "4", "3", "3"),
                     ("16", "9", "9", "9", "9"),
                     BASE + ("--ma", "1")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
