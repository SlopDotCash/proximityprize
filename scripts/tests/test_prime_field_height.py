"""--height validation for the prime-field multiplier probe.

``--height 0`` printed the first prime's orbit line and then died
with a ValueError traceback from first_collision.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_prime_field_multiplier_height.py"


class PrimeFieldHeight(unittest.TestCase):
    def test_nonpositive_height_refused_before_output(self):
        for height in ("0", "-1", "365375409332725729550921208179070755120141565953"):
            with self.subTest(height=height):
                result = subprocess.run(
                    [sys.executable, str(PROBE), "--height", height],
                    capture_output=True, text=True, timeout=120)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_small_height_still_runs(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "--height", "2"],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("height=2", result.stdout)


if __name__ == "__main__":
    unittest.main()
