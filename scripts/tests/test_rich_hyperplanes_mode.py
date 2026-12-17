"""Mode validation for the rich-hyperplanes enumeration.

An unknown mode matched no branch, printed nothing, and exited 0;
extra arguments after a valid mode were ignored.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/structured_list_profile/rich_hyperplanes.py"


class RichHyperplanesMode(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_unknown_mode_refused(self):
        for args in [("bogus",), ("16-3",), ("small", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
