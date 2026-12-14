"""Argument validation for the transfer-wall-referee (32,6,97) census.

Extra arguments were dropped, a missing census file tracebacked
in open(), a short or non-hex line tracebacked, and an empty
file printed empty counts, exit 0, as if the referee check
had run over the census."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_wall_referee/census_32_6_97.py"


class Census32697Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('a', 'b'), ('/nonexistent-raw-census.txt',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_fixture_still_works(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            fixture = Path(tmp) / "raw.txt"
            fixture.write_text("3f fc0 3f000\n", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(PROBE), str(fixture)],
                capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("classes read: 1", result.stdout)


if __name__ == "__main__":
    unittest.main()
