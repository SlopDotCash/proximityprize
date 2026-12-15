"""fourth_order_lists_weighted_order_limit and list_inverse_theorem_average_involution must refuse abbreviated option spellings."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = [ROOT / "scripts/probes/fourth_order_lists/weighted_order_limit.py", ROOT / "scripts/probes/list_inverse_theorem/average_involution.py"]


class FourthOrderListsWeightedOrderLimitListInverseTheoremAverageInvolutionAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, script, *args):
        return subprocess.run(
            [sys.executable, str(script), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_help_refused(self):
        for script in SCRIPTS:
            with self.subTest(script=script.name):
                result = self.run_script(script, "--hel")
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)

    def test_exact_help_still_works(self):
        for script in SCRIPTS:
            with self.subTest(script=script.name):
                result = self.run_script(script, "--help")
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("usage:", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
