"""structured list closure search probe missing-argument validation.

The probe requires S K R TRIALS but indexing sys.argv without a length check
made a missing argument die with an IndexError traceback instead of a
usage message.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/structured_list_profile/closure_search.py"


class StructuredListClosureSearchMissingArguments(unittest.TestCase):
    def test_missing_arguments_refused_with_usage(self):
        cases = [()] + ([("1",) * 3] if 3 else [])
        for args in cases:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                    cwd=PROBE.parent,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
