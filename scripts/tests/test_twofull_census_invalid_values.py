"""p2 two-full census invalid-value validation.

A pid outside [0, nproc) took no branch and still wrote a census file
whose stats say extended == 0; an unusable degree set, tmin > n, or a
negative nproc did the same. Each empty-but-complete shard silently
empties the quartet search built on the census.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_mca_eighth/twofull_census.py"


class TwofullCensusInvalidValues(unittest.TestCase):
    def test_impossible_parameters_refused_without_writing_a_census(self):
        cases = [
            ("64", "6", "13", "8,9", "3", "3"),
            ("64", "6", "13", "8,9", "3", "-1"),
            ("64", "6", "13", "8,9", "0", "0"),
            ("64", "6", "13", "8,9", "-2", "0"),
            ("64", "0", "13", "8,9", "1", "0"),
            ("64", "65", "13", "8,9", "1", "0"),
            ("64", "6", "-1", "8,9", "1", "0"),
            ("64", "6", "13", "0", "1", "0"),
            ("64", "6", "13", "33", "1", "0"),
            ("48", "6", "13", "8,9", "1", "0"),
            ("x", "6", "13", "8,9", "1", "0"),
        ]
        for args in cases:
            with self.subTest(args=args), tempfile.TemporaryDirectory() as directory:
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60, cwd=directory)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("Traceback", result.stderr)
                self.assertEqual(list(Path(directory).glob("census_*.json")), [])


if __name__ == "__main__":
    unittest.main()
