"""Argument validation for the smooth split locators probe.

Extra positional arguments were ignored and the default-field search
ran to completion exiting 0; a composite P such as 65 never returned
from the primitive-root search instead of being refused up front.
"""

import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_smooth_split_locators.py"


class SmoothSplitLocatorsArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("97", "999"), ("65",), ("98",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertNotIn("disjoint_collinear_triples", result.stdout)

    def test_primality_check(self):
        spec = importlib.util.spec_from_file_location("smooth_split_probe", PROBE)
        module = importlib.util.module_from_spec(spec)
        saved = sys.argv
        sys.argv = [str(PROBE)]
        try:
            spec.loader.exec_module(module)
        finally:
            sys.argv = saved
        for n in (97, 193, 2, 37, 1_000_000_007):
            with self.subTest(n=n):
                self.assertTrue(module._is_prime(n))
        for n in (0, 1, 65, 98, 561, 193 * 197):
            with self.subTest(n=n):
                self.assertFalse(module._is_prime(n))


if __name__ == "__main__":
    unittest.main()
