"""Argument validation for the hdinf cap search.

``scan --m 1000 --nexp 8`` died on the evaluator's assert, and
``trend`` silently ignored --d/--m/--seed/--rounds (it scans a fixed
grid with its own round count).  ``selftest`` likewise ignored every
option (it runs a fixed grid), and abbreviated long options such as
``--ra`` for ``--rate`` were accepted.
"""

import runpy
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdinf_cap_search.py"


class HdinfCapArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_scan_and_trend_keep_distinct_round_defaults(self):
        parse = runpy.run_path(str(PROBE))["parse_args"]
        self.assertEqual(parse(["scan"]).rounds, 200)
        self.assertEqual(parse(["trend"]).rounds, 150)
        self.assertEqual(parse(["trend", "--rounds", "0"]).rounds, 0)
        self.assertEqual(parse(["scan"]).rate, 2)
        self.assertEqual(parse(["scan"]).nexp, 18)
        self.assertEqual(parse(["selftest"]).rate, 2)
        self.assertEqual(parse(["selftest"]).nexp, 18)

    def test_selftest_orphans_and_abbreviations_refused(self):
        for args in [("selftest", "--rate", "2"), ("selftest", "--d", "3"),
                     ("selftest", "--m", "64"), ("selftest", "--nexp", "18"),
                     ("selftest", "--rounds", "0"),
                     ("selftest", "--seed", "0"),
                     ("scan", "--ra", "2"), ("scan", "--n", "18"),
                     ("scan", "--ro", "0"), ("scan", "--s", "0"),
                     ("scan", "--h")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_bad_arguments_refused_before_searching(self):
        for args in [("scan", "--m", "1000", "--nexp", "8"),
                     ("trend", "--d", "6"), ("trend", "--d", "3"),
                     ("trend", "--m", "64"), ("trend", "--seed", "0"),
                     ("trend", "--nexp", "5"),
                     ("trend", "--m", "32"),
                     ("trend", "--seed", "7")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
