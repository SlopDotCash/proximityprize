"""Argument validation for the cubic-benefit reality check.

With no input files it reported "0 maps checked" and exited 0;
a missing or repeated file and bogus n/m tracebacked or repeated
the check.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/check_reality.py"


class CheckRealityArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_checking(self):
        with tempfile.TemporaryDirectory() as folder:
            data = Path(folder) / "data.txt"
            data.write_text("HIT 2 2 2 11 22 44")
            self.assert_refused("12", "2", str(data))
            alias = Path(folder) / "alias"
            alias.hardlink_to(data)
            self.assert_refused("8", "2", str(data), str(alias))
            data.write_text("")
            for args in [("16", "4"), ("16", "4", str(Path(folder) / "missing")),
                         ("16", "4", str(data), str(data)),
                         ("x", "4", str(data)), ("0", "4", str(data)),
                         ("16", "-1", str(data)), ("16",)]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
