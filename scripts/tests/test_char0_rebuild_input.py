"""Input validation for the characteristic-0 k=2 rebuild probe.

An empty file (or one with no FEAS lines) printed "rebuilt: 0;
failed: 0" and exited 0, checking nothing; a malformed FEAS line or
a missing file tracebacked, and extra arguments were ignored.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/char0_rebuild_k2.py"


class Char0RebuildInput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_records_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "bad.txt"
            path.write_bytes(b"\xff")
            self.assert_refused(str(path))
            for line in ['FEASx 17 | 0:0 4611685941117976576:1 2:3', 'FEAS 17 | 0:0 1:1 2:3', 'FEAS 17 | 0:0 4611685941117976576:1 0:0']:
                path.write_text(line)
                with self.subTest(line=line):
                    self.assert_refused(str(path))

    def test_bad_input_refused_before_rebuilding(self):
        with tempfile.TemporaryDirectory() as folder:
            empty = Path(folder) / "empty.txt"
            empty.write_text("")
            nofeas = Path(folder) / "nofeas.txt"
            nofeas.write_text("hello\n")
            bad = Path(folder) / "bad.txt"
            bad.write_text("FEAS nonsense\n")
            for args in [(str(empty),), (str(nofeas),), (str(bad),),
                         (str(Path(folder) / "missing.txt"),),
                         (str(empty), "extra"), ()]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
