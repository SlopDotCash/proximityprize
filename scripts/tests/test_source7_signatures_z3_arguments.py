"""Argument validation for the source-seven signatures Z3 probe.

--signatures 0 indexed root[0] of an empty model, a second-member
intersection slice with fewer than two signatures (or out-of-range
sizes) tracebacked, negative timeout/threads/witness caps and an
out-of-range --regular-count were handed to the solver as a
misleading UNSAT, negative --heuristic-restarts exited 1 with no
output, and the z3 import at module top blocked even the pure
heuristic path where z3 is absent.  The heuristic path also
silently dropped the exact-backend solver knobs
(--timeout-ms/--engine/--pb-solver/--threads), the exact path
silently dropped --seed/--heuristic-steps, and abbreviated long
options such as --eng/--thr were accepted.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = (ROOT / "scripts/probes"
         / "probe_rate_quarter_noeight_source7_signatures_z3.py")


class Source7SignaturesZ3Arguments(unittest.TestCase):
    def test_pure_heuristic_can_still_find_a_model(self):
        result = subprocess.run(
            [sys.executable, "-S", str(PROBE), "--signatures", "3",
             "--heuristic-restarts", "1", "--heuristic-steps", "10"],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("'heuristic': 'sat'", result.stdout)

    def test_bad_arguments_refused_before_z3(self):
        cases = [
            ("--signatures", "0"),
            ("--signatures", "-1"),
            ("--signatures", "1", "--second-root-intersection", "1",
             "--second-missed-intersection", "1"),
            ("--second-root-intersection", "4",
             "--second-missed-intersection", "0"),
            ("--second-root-intersection", "3",
             "--second-missed-intersection", "2"),
            ("--max-balanced-witnesses", "-1"),
            ("--timeout-ms", "-1"),
            ("--timeout-ms", str(2**32)),
            ("--threads", str(2**32)),
            ("--threads", "0"),
            ("--regular-count", "-1"),
            ("--signatures", "3", "--regular-count", "4"),
            ("--heuristic-restarts", "-1"),
            ("--heuristic-restarts", "1", "--heuristic-steps", "0"),
            ("--seed", "-1"),
            # Exact-backend knobs orphaned on the heuristic path,
            # including values equal to the old defaults.
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--timeout-ms", "5000"),
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--engine", "smt"),
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--engine", "qffd"),
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--pb-solver", "circuit"),
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--threads", "1"),
            # Heuristic knobs orphaned on the exact path.
            ("--seed", "466"),
            ("--heuristic-steps", "20000"),
            # Abbreviated long options.
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--eng", "smt"),
            ("--signatures", "3", "--heuristic-restarts", "1",
             "--heuristic-steps", "10", "--thr", "4"),
            ("--signatures", "3", "--heuristic-r", "1"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
