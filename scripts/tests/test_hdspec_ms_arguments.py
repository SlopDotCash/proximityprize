"""Grid-argument validation for the spectral cap search.

``--ms ''``/``--ms abc`` trace-backed inside the validation itself,
duplicate ``--ms`` entries repeated the whole expensive scan, and an
``m`` above ``k-1`` died on the evaluator's assert.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdspec_search.py"


class HdspecMsArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_ms_refused_before_searching(self):
        for args in [("trend", "--ms", ""),
                     ("trend", "--ms", "abc"),
                     ("trend", "--ms", "32,,64"),
                     ("trend", "--ms", "32,32"),
                     ("paramtrend", "--ms", "64,64"),
                     ("trend", "--ms", "0"),
                     ("scan", "--m", "1000", "--nexp", "8"),
                     ("trend", "--ms", "32,1000", "--nexp", "8")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
