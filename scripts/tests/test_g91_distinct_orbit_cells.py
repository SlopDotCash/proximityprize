"""Cell validation for the G91 distinct-orbits census.

The census is over the dyadic subgroup mu_n in F_p, but ``--cell``
accepted anything: a non-dyadic ``6,13`` and the trivial ``1,257``
(empty census) both printed rows and exited 0, a repeated cell ran
twice, and malformed/composite cells died with tracebacks -- after
earlier cells had already printed.  The sibling unordered-core census
refuses all of these.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_g91_depth_five_distinct_orbits.py"


class G91DistinctOrbitCells(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("subsets=", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_cells_refused(self):
        for args in [("--cell=6,13",), ("--cell=1,257",),
                     ("--cell=8,97", "--cell=8,97"),
                     ("--cell=8",), ("--cell=8,97,9",),
                     ("--cell=8,255",), ("--cell=8,239",),
                     ("--cell=x,97",),
                     ("--cell=8,97", "--cell=6,13")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
