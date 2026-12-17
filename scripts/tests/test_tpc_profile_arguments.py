"""tpc_profile probe argument validation.

Missing arguments used to die with an IndexError traceback, extra
arguments were silently ignored, and a non-integer N or d died with a
ValueError traceback instead of a usage message.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_point_counting/tpc_profile.py"


class TpcProfileArguments(unittest.TestCase):
    def test_invalid_arguments_refused_with_usage(self):
        for args in [(), ("8",), ("8", "3"), ("8", "3", "in.jsonl", "extra"),
                     ("x", "3", "in.jsonl"), ("8", "x", "in.jsonl")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                    cwd=PROBE.parent,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("usage:", result.stderr.lower())
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
