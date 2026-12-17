"""Census integer spelling for the quarter-32 affine survivor verifier.

The census producer (probe_quarter_32_affine_symmetries.cpp) prints
integers with std::cout, i.e. plain decimal. The verifier parsed them
with bare int(), which also accepts non-canonical spellings such as
'+1', '01', '1_0', and non-ASCII digits in this certificate file.
Its argparse also accepted the abbreviated '--h' for '--help'.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/verify_quarter_32_affine_survivors.py"


class VerifyQuarter32AffineSurvivorsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )

    def test_abbreviated_help_refused(self):
        result = self.run_probe("--h")
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, "")
        self.assertIn("usage:", result.stderr)

    def test_non_canonical_census_integers_refused(self):
        lines = [
            "layout +1 0 0 0 0 0\n",
            "layout 01 0 0 0 0 0\n",
            "cyclic 1_0 2 survivors 0\n",
            "cyclic 1 2 survivors 00\n",
            "Klein 1 2 3 \u0664 survivors 0\n",
        ]
        with tempfile.TemporaryDirectory() as directory:
            for index, line in enumerate(lines):
                path = Path(directory) / f"census{index}.txt"
                path.write_text(line, encoding="utf-8")
                with self.subTest(line=line.strip()):
                    result = self.run_probe(str(path))
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("non-canonical integer", result.stderr)
                    self.assertNotIn("Traceback", result.stderr)

    def test_plain_decimal_spelling_not_flagged_non_canonical(self):
        # A canonically spelled (but incomplete) census still fails the
        # totals check, just not as a non-canonical integer.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "census.txt"
            path.write_text("cyclic 1 2 survivors 0\n", encoding="utf-8")
            result = self.run_probe(str(path))
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertNotIn("non-canonical integer", result.stderr)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
