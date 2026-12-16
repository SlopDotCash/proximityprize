"""Argument validation for the fourth order lists verify order2 profiles probe.

The probe takes no arguments but only echoed them in its command
line, so a typo'd flag ran the full check and printed its verdict
as if the requested run had happened."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/verify_order2_profiles.py"


class VerifyOrder2ProfilesArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('--bogus',), ('extra',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_run_still_works(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), *()],
            capture_output=True, text=True, timeout=300, cwd=PROBE.parent,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('errors=', result.stdout)


if __name__ == "__main__":
    unittest.main()


class VerifyOrder2ProfilesArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/fourth_order_lists/verify_order2_profiles.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in []]
            result = subprocess.run(
                [sys.executable, *['-O'], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('assertions', result.stderr)


if __name__ == "__main__":
    unittest.main()
