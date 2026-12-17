"""Mode/argument validation for the support-4 t6 hill-climb probe.

The verify modes are early-return branches, so combining them
silently ran only the first: ``--verify-known --verify-best-bad``
exited 0 without ever verifying the known certificate, and
``--output`` alongside a verify mode was ignored.  ``--restarts 0``
or ``--steps 0`` searched nothing and died on ``assert best is not
None``; a negative seed and a missing ``--verify`` file trace-backed.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_support4_t6_f17.py"


class Support4ModeArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("bad_scalars", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_combinations_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = str(Path(tmp) / "out.json")
            for args in [("--verify-known", "--verify-best-bad"),
                         ("--verify-known", "--output", out),
                         ("--restarts", "0"), ("--steps", "0"),
                         ("--seed", "-1", "--restarts", "1", "--steps", "1"),
                         ("--verify", "/nonexistent-xyz.json")]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
