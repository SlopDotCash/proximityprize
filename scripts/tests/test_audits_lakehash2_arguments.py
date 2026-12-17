"""Argument validation for the audits lakehash2 probe.

With no file it exited 0 silently, hashing nothing, and a
missing or unreadable file tracebacked in open()."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p1mcahalf/lakehash2.py"


class Lakehash2Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(), ('/nonexistent-hash-input.lean',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_fixture_still_works(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            fixture = Path(tmp) / "FirstPrimeSepticCores.lean"
            fixture.write_bytes(b"theorem sample : True := trivial\n")
            result = subprocess.run(
                [sys.executable, str(PROBE), str(fixture)],
                capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("FirstPrimeSepticCores.lean target ", result.stdout)


if __name__ == "__main__":
    unittest.main()
