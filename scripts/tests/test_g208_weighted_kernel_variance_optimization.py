"""Optimization-mode regression tests for the G208 variance-law probe.

Bare ``assert`` statements are compiled out by ``python -O`` / ``-OO``, so a
probe guarding its exact cells with ``assert`` would silently print wrong
variance figures with exit 0 under optimization. These tests pin
``scripts/probes/g208_weighted_kernel_variance_law.py`` to fail closed in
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
    / "g208_weighted_kernel_variance_law.py"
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


class TestG208Optimization(unittest.TestCase):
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
            self.assertIn("QW=354368", result.stdout)
            self.assertIn("QW=11063360", result.stdout)
        self.assertEqual(len({result.stdout for result in runs}), 1)

    def test_corrupted_recorded_value_is_rejected_under_optimization(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        self.assertIn("(113, 8, 354368)", source)
        with tempfile.TemporaryDirectory() as tmp:
            corrupted = Path(tmp) / "probe_corrupted.py"
            corrupted.write_text(
                source.replace("(113, 8, 354368)", "(113, 8, 354369)", 1),
                encoding="utf-8",
            )
            for flags in ((), ("-O",), ("-OO",)):
                result = _run_probe(corrupted, flags)
                self.assertNotEqual(result.returncode, 0, flags)


if __name__ == "__main__":
    unittest.main()
