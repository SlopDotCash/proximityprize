"""Argument validation for the hdinf cap search.

``scan --m 1000 --nexp 8`` died on the evaluator's assert, and
``trend`` silently ignored --d/--m/--seed/--rounds (it scans a fixed
grid with its own round count).
"""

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

    def test_bad_arguments_refused_before_searching(self):
        for args in [("scan", "--m", "1000", "--nexp", "8"),
                     ("trend", "--d", "6"),
                     ("trend", "--m", "32"),
                     ("trend", "--seed", "7")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
