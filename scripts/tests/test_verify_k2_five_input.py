"""Input validation for the k2_five configuration verifier.

An empty file, a file with no CFG lines, or a non-positive nmax
printed an empty summary and exited 0, verifying nothing; malformed
CFG lines and a missing file tracebacked, and extra arguments were
ignored.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/verify_k2_five.py"


class VerifyK2FiveInput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_input_refused_before_verifying(self):
        with tempfile.TemporaryDirectory() as folder:
            empty = Path(folder) / "empty.txt"
            empty.write_text("")
            bad = Path(folder) / "bad.txt"
            bad.write_text("CFG 1 2\n")
            out = Path(folder) / "out.txt"
            out.write_text("CFG 1 2 999\n")
            good = Path(folder) / "good.txt"
            good.write_text("CFG 1 2 3\n")
            for args in [(str(empty),), (str(bad),), (str(out),),
                         (str(good), "0"), (str(good), "-1"),
                         (str(good), "x"),
                         (str(Path(folder) / "missing.txt"),),
                         (str(good), "1", "extra"), ()]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
