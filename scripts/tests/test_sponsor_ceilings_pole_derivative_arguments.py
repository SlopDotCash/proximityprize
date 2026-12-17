"""Checker validation for the sponsor-ceilings pole derivative probe.

A missing checker tracebacked in Path.resolve(strict=True), and
a directory or non-executable file tracebacked in subprocess
after the triangular basis was built."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_ceilings/pole_derivative.py"


class PoleDerivativeArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(), ('a', 'b')]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_non_executable_checker_refused(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            plain = Path(tmp) / "checker"
            plain.write_text("not a checker\n", encoding="utf-8")
            for out in [str(plain), tmp, str(Path(tmp) / "missing")]:
                with self.subTest(out=out):
                    self.assert_refused(out)


if __name__ == "__main__":
    unittest.main()
