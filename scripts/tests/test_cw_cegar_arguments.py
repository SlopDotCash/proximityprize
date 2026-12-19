"""cw_cegar argument validation.

--maxit <= 0 skipped the loop and printed MAXIT exit 0 without solving; out-of-domain sizes/s made the encoding meaningless.
Validation runs before any solver import, so these cases need no pysat.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fewhead_circle_walk/cw_cegar.py"


class CwCegarArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [("16","3","3","3","3","--maxit","0"), ("16","3","3","3","3","--maxit","-1"), ("16","3","3","3","3","--max","1"), ("16","3","3","3","3","--s","4"), ("24","3","3","3","3"), ("16","0","0","0","0"), ("16","3","0","3","3"), ("16","3","4","3","3"), ("16","9","9","9","9")]:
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
