"""cubic_benefit_char0_run128_s0 must refuse arguments instead of starting the census."""
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/cubic_benefit_char0/run128_s0.sh"


class CubicBenefitChar0Run128S0ArgumentsTests(unittest.TestCase):
    def test_arguments_refused(self):
        result = subprocess.run(
            ["bash", str(SCRIPT), "--bogus"],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("Usage:", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
