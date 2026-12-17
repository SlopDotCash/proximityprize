"""Argument validation for the quarter-monomial mu128/mu256 census.

--jobs 0 or negative reached multiprocessing.Pool (after the
cyclic control) and tracebacked; the flint-backed sibling import at
module top also blocked argument handling where flint is absent.
The parser also accepted unambiguous abbreviations (``--job 4``
for the documented ``--jobs 4``, ``--g 128`` for ``--grid 128``),
starting the census under a spelling no document uses.
"""

import runpy
import subprocess
from types import SimpleNamespace
from unittest import mock
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_monomial_mu128_mu256.py"


class QuarterMonomialArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_worker_entry_point_has_no_main_process_dependency(self):
        calls = []
        fake = SimpleNamespace(check_one_parameter=lambda *args: calls.append(args))
        with mock.patch.dict(sys.modules, {"probe_quarter_monomial_mu64": fake}):
            worker = runpy.run_path(str(PROBE))["check_tuple"]
            worker((0, 1, 2, 3), [1])
        self.assertEqual([free for _, free, _ in calls], list(range(4)))

    def test_bad_jobs_refused_before_census(self):
        for args in [("--jobs", "0"), ("--jobs", "-2")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_arguments_refused(self):
        for args in [("--j", "4"), ("--jo", "4"), ("--job", "4"),
                     ("--g", "128"), ("--gr", "128"), ("--gri", "128"),
                     ("--h",), ("--he",), ("--hel",),
                     ("--grid", "64")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 0, result.stderr)
                for option in ("--jobs", "--grid"):
                    self.assertIn(option, result.stdout)


if __name__ == "__main__":
    unittest.main()
