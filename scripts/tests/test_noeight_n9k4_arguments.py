"""Argument validation for the noeigth n9k4 weight-3 lines probe.

``--samples 0`` and ``--batch-size 0`` died with a ValueError traceback
from inside ``run`` instead of a clean refusal, a negative ``--seed``
trace-backed from the RNG, and repeated ``--domain-indices`` did the
same -- even though sibling probes refuse these via ``parser.error``.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_noeight_n9k4_weight3_lines.py"


class NoeightN9k4Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused_cleanly(self):
        for args in [("--samples", "0"), ("--batch-size", "0"),
                     ("--samples", "1", "--seed", "-1"),
                     ("--samples", "1", "--domain-indices",
                      "0", "0", "1", "2", "3", "4", "5", "6", "7")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
