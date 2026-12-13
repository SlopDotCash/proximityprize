"""Argument validation for the transfer-separating-inputs PL heuristic.

With no file it printed only the production numbers, exit 0,
comparing nothing; a missing file tracebacked in open(); and a
file without an n=/p= header or histogram lines tracebacked on
a None regex match."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_separating_inputs/pl_heuristic.py"


class PlHeuristicArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(), ('/nonexistent-pl-file.txt',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_fixture_still_works(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            fixture = Path(tmp) / "pl_32_97.txt"
            fixture.write_text(
                "n=32 p=97\nm=6 canonA=10 PLmax=3 hist PL: 0 0 1 |\n",
                encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(PROBE), str(fixture)],
                capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("n=32 p=97 m=6:", result.stdout)


if __name__ == "__main__":
    unittest.main()
