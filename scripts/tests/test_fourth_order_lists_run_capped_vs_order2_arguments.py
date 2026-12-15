"""fourth_order_lists_run_capped_vs_order2 must refuse invalid arguments instead of proceeding."""
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/fourth_order_lists/run_capped_vs_order2.sh"


class FourthOrderListsRunCappedVsOrder2ArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        result = subprocess.run(
            ["bash", str(SCRIPT), "--bogus"],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("Usage:", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
