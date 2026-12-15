"""probe_rate_quarter_unique_core_syndrome_signatures must refuse abbreviated option spellings."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/probe_rate_quarter_unique_core_syndrome_signatures.py"


class ProbeRateQuarterUniqueCoreSyndromeSignaturesAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_help_refused(self):
        result = self.run_script("--hel")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_exact_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("usage:", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
