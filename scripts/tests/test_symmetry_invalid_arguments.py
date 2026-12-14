"""Refuse invalid arguments to the transfer symmetry probe."""

import subprocess
import sys
import unittest
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/symmetry.py"


class TestSymmetryInvalidArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_invalid_file_refused_before_results(self):
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp) / "raw"
            for tail in (b"SOL 1 2", b"1 2 10", b"\xff"):
                raw.write_bytes(b"SOL 1 2 4\n" + tail + b"\n")
                self.assert_refused("4", "--file", str(raw))

    def test_invalid_arguments_refused(self):
        for args in [('x', '1', '2', '3'), ('8', 'zz', '2', '3'), ('8', '1', '2', '3', 'extra'), ('x', '--file', 'raw'), ('8', '--file', 'raw', 'extra'), ('4', '-1', '1', '2'), ('4', '1F', '1', '2'), ('4', '10', '1', '2'), ('0', '0', '0', '0')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
