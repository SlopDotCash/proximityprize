"""Optimization-mode regression tests for the G207 magnitude no-go probe.

The probe's certificate guards were bare ``assert`` statements, which
``python -O`` / ``-OO`` compile out, and its two headline inequalities were
only printed: a failing inequality still exited 0. These tests pin
``scripts/probes/g207_weighted_kernel_magnitude_nogo.py`` to fail closed in
every optimization mode.
"""

import ast
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROBE_PATH = (
    Path(__file__).resolve().parents[1]
    / "probes"
    / "g207_weighted_kernel_magnitude_nogo.py"
)


def _run_probe(probe_path, extra_flags=(), extra_env=None):
    env = dict(os.environ)
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        [sys.executable, *extra_flags, str(probe_path)],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )


class TestG207Optimization(unittest.TestCase):
    def test_no_bare_assert_in_probe(self):
        tree = ast.parse(PROBE_PATH.read_text(encoding="utf-8"))
        bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(bare_asserts, [])

    def test_probe_output_identical_across_optimization_modes(self):
        runs = [
            _run_probe(PROBE_PATH),
            _run_probe(PROBE_PATH, ("-O",)),
            _run_probe(PROBE_PATH, ("-OO",)),
            _run_probe(PROBE_PATH, extra_env={"PYTHONOPTIMIZE": "1"}),
        ]
        for result in runs:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("LHS>RHS: True", result.stdout)
            self.assertIn("M5^2(73)>M5^2(113): True", result.stdout)
        self.assertEqual(len({result.stdout for result in runs}), 1)

    def test_corrupted_certificate_guard_is_rejected_under_optimization(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        self.assertIn("sum(R) == Cr", source)
        with tempfile.TemporaryDirectory() as tmp:
            corrupted = Path(tmp) / "probe_corrupted.py"
            corrupted.write_text(
                source.replace("sum(R) == Cr", "sum(R) == Cr + 1", 1),
                encoding="utf-8",
            )
            for flags in ((), ("-O",), ("-OO",)):
                result = _run_probe(corrupted, flags)
                self.assertNotEqual(result.returncode, 0, flags)

    def test_failed_inequality_exits_nonzero(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        self.assertIn("cross_gt(449, i1, 41, n1, 5)", source)
        with tempfile.TemporaryDirectory() as tmp:
            corrupted = Path(tmp) / "probe_corrupted.py"
            corrupted.write_text(
                source.replace(
                    "cross_gt(449, i1, 41, n1, 5)",
                    "cross_gt(41, n1, 449, i1, 5)",
                    1,
                ),
                encoding="utf-8",
            )
            for flags in ((), ("-O",), ("-OO",)):
                result = _run_probe(corrupted, flags)
                self.assertNotEqual(result.returncode, 0, flags)
                self.assertIn("LHS>RHS: False", result.stdout)


if __name__ == "__main__":
    unittest.main()
