"""Refuse abbreviated and unknown arguments to the combined 722350 probe.

The probe's only option is --full, which launches the expensive residual
census recompute. Abbreviations such as --fu must not be silently accepted
as --full; only the exact --full and -h/--help spellings work."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/combined_722350.py"


class TestCombined722350Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertEqual(result.returncode, 2, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_full_arguments_refused(self):
        for args in [("--f",), ("--fu",), ("--ful",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_help_arguments_refused(self):
        for args in [("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()


class Combined722350ArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/fourth_order_lists/combined_722350.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in ['--full', '--full']]
            result = subprocess.run(
                [sys.executable, *[], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn('usage:', result.stderr)


if __name__ == "__main__":
    unittest.main()
