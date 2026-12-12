"""Argument validation for the mu16 cubic four-clique probe.

Extra positional arguments were ignored and the default-field search
ran to completion exiting 0; a composite P such as 65 died later in a
traceback instead of being refused up front.
"""

import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_mu16_cubic_four_clique.py"


class CubicFourCliqueArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("97", "999"), ("65",), ("98",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("four_cliques_found", result.stdout)

    def test_prime_dividing_miller_rabin_base_accepted(self):
        # 193 divides the Miller-Rabin base 28178 and is 1 mod 16.
        spec = importlib.util.spec_from_file_location("cubic_four_clique", PROBE)
        module = importlib.util.module_from_spec(spec)
        saved = sys.argv
        sys.argv = [str(PROBE)]
        try:
            spec.loader.exec_module(module)
        finally:
            sys.argv = saved
        self.assertEqual(28178 % 193, 0)
        self.assertEqual((193 - 1) % module.ORDER, 0)
        self.assertTrue(module._is_prime(193))
        for n in range(2, 2000):
            expected = n > 1 and all(n % q for q in range(2, int(n**0.5) + 1))
            self.assertEqual(module._is_prime(n), expected, n)


if __name__ == "__main__":
    unittest.main()
