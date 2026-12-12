"""Argument-validation tests for probe_mu32_modp_ratio_verify.py.

The hits are masks over mu_N in F_p.  A composite modulus or an N that does
not divide p - 1 verified hits over a repeated non-domain, and any mode
other than "pencil" (including a typo) silently skipped the collinearity
check while the output still claimed exact solutions under that mode name.
Mask bits at or above N were dropped.  Such invocations must be refused.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_mu32_modp_ratio_verify.py")


class Mu32ModpRatioVerifyArguments(unittest.TestCase):
    def run_probe(self, hit_text, *args):
        with tempfile.NamedTemporaryFile(
                "w", suffix=".txt", delete=False) as handle:
            handle.write(hit_text)
            path = handle.name
        try:
            return subprocess.run(
                [sys.executable, str(PROBE), *args, path],
                capture_output=True, text=True, timeout=60)
        finally:
            Path(path).unlink(missing_ok=True)

    def test_valid_hit_verifies(self):
        result = self.run_probe("HIT 0x1 0x2 0x4\n", "97", "32", "cycle")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("exact cycle solutions 1", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ("HIT 0x1 0x2 0x4\n", ("91", "10", "cycle")),   # composite p
            ("HIT 0x1 0x2 0x4\n", ("97", "10", "cycle")),   # 10 does not divide 96
            ("HIT 0x1 0x2 0x4\n", ("97", "15", "cycle")),   # odd N, no antipode
            ("HIT 0x1 0x2 0x4\n", ("97", "32", "pencill")),  # typo skipped check
            ("HIT 0x100000000 0x2 0x4\n", ("97", "32", "cycle")),  # bit 32
            ("HIT 0x1 0x2\n", ("97", "32", "cycle")),        # missing mask
        ]
        for hit_text, args in cases:
            with self.subTest(args=args, hit_text=hit_text):
                result = self.run_probe(hit_text, *args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
