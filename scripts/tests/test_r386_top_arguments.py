"""--top validation for the R386 unique-root strata census.

``--top -1`` sliced ``rows[:-1]``, printing all but the last vanishing
relation instead of a top list, and ``--top 0`` printed an empty list
under the "top vanishing relations" header; both exited 0.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_r386_unique_root_strata.py"


class R386TopArguments(unittest.TestCase):
    def assert_refused(self, top):
        result = subprocess.run(
            [sys.executable, str(PROBE),
             "--n", "8", "--p", "73", "--top", top],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"top={top}")
        self.assertNotIn("top vanishing", result.stdout, f"top={top}")
        self.assertNotIn("Traceback", result.stderr, f"top={top}")

    def test_nonpositive_top_refused(self):
        for top in ("-1", "0"):
            with self.subTest(top=top):
                self.assert_refused(top)


if __name__ == "__main__":
    unittest.main()
