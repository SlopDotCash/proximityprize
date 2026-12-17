"""Argument validation for the mu256 locator-windows probe.

A negative or unit --block was passed to the BKZ reduction for the
nine-site case, an explicit --block alongside --case five-pairs was
silently ignored (that case always uses exact LLL), the flint
import at module top blocked argument handling where flint is
absent, and abbreviated long options were silently accepted as
the documented spellings.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu256_locator_windows.py"


class Mu256LocatorWindowsArguments(unittest.TestCase):
    def test_expanded_field_logs_without_flint(self):
        program = (
            "from pathlib import Path\n"
            "from scripts.probes import probe_mu256_locator_windows as windows\n"
            "fields = windows.verify_fields(Path(windows.__file__).with_name('mu256_unit_logs.json'))\n"
            "assert [len(windows.expanded_logs(f)) for f in fields] == [256, 256]\n"
        )
        result = subprocess.run([sys.executable, "-S", "-c", program], cwd=ROOT,
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_bad_or_ignored_block_refused_before_flint(self):
        for args in [("--block", "-1"), ("--block", "1"),
                     ("--case", "five-pairs", "--block", "37"),
                     ("--case", "nine", "--block", "-2")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_abbreviated_long_options_refused(self):
        for args in [("--fi", "1"), ("--ca", "nine"), ("--bl", "37")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
