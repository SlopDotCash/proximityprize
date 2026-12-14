"""Refuse invalid arguments to the p1mcahalf ctx probe."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p1mcahalf/ctx.py"


class TestP1mcahalfCtxInvalidArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('x', 'wide'), ('x', '1.5'), (), ('[', '2'), ('import', '-5')]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_missing_file_after_readable_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            good = Path(tmp) / "good.txt"
            good.write_text("needle here\n", encoding="utf-8")
            missing = str(Path(tmp) / "missing.txt")
            result = subprocess.run(
                [sys.executable, str(PROBE), "needle", "2", str(good), missing],
                capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn("missing.txt", result.stderr)
            self.assertIn("usage:", result.stderr)

if __name__ == "__main__":
    unittest.main()
