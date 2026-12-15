"""Argument validation for the plane-margin certificate probe.

Duplicate --rates repeated the certification for that rate, and a
missing/non-executable --counter was only discovered inside it.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/plane_margin.py"


class PlaneMarginArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120,
                                cwd=PROBE.parent)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_certifying(self):
        with tempfile.TemporaryDirectory() as directory:
            plain = Path(directory) / "plain"; plain.write_text("x")
            for args in [("--rat", "2"), ("--coun", "x"), ("--hel",),
                         ("--rates", "2", "2"),
                         ("--counter", str(Path(directory) / "absent")),
                         ("--counter", str(plain)),
                         ("--counter", directory)]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
