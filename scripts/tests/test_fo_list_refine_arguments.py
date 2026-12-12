"""Argument validation for the LIST first-order refinement scan.

Ranges were parsed one rate at a time inside the scan loop, so a bad
later range tracebacked after earlier rates had already printed;
step <= 0, lo > hi and lo = 0 crashed, Cmax <= 0 overflowed on an
infinite bound, and extra arguments were silently ignored. The fine
refine also scanned m <= 0 when step exceeded the best m.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_regime/fo_list_refine.py"
GOOD = ("100:110:10",) * 4


class FoListRefineArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_scanning(self):
        for args in [(), ("10",), ("10",) + GOOD[:3],
                     ("10",) + GOOD + ("extra",),
                     ("x",) + GOOD, ("0",) + GOOD, ("-5",) + GOOD,
                     ("10", "100:200:0") + GOOD[:3],
                     ("10", "100:200:-5") + GOOD[:3],
                     ("10", "200:100:10") + GOOD[:3],
                     ("10", "0:10:10") + GOOD[:3],
                     ("10", "1:2") + GOOD[:3],
                     ("10", "1:2:3:4") + GOOD[:3],
                     ("10", "a:b:c") + GOOD[:3],
                     # Bad fourth range: nothing may print first.
                     ("10",) + GOOD[:3] + ("200:100:10",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_run_still_reports_all_rates(self):
        result = self.run_probe("10", *GOOD)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.count("LIST rate"), 4)

    def test_refine_never_scans_nonpositive_m(self):
        result = self.run_probe("10", "1:110:100", *GOOD[:3])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.count("LIST rate"), 4)


if __name__ == "__main__":
    unittest.main()
