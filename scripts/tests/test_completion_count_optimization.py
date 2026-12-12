"""Optimization-mode regression tests for the completion-count probe.

Bare ``assert`` statements are compiled out by ``python -O`` / ``-OO``, so a
probe that guards a certificate with ``assert`` would silently print a wrong
completion bound with exit 0 under optimization. These tests pin the probe at
``scripts/probes/probe_completion_count.py`` (run by the completion-count
workflow's arithmetic job) to fail closed in every optimization mode:

* the probe contains no bare ``assert`` statements at all;
* the probe exits 0 and prints byte-identical stdout with no flags, ``-O``,
  ``-OO`` and ``PYTHONOPTIMIZE=1``;
* an ``E0`` corruption that moves the bound off 4806 is rejected under plain,
  ``-O`` and ``-OO`` without printing the wrong bound;
* an ``E0`` corruption that makes the margin non-positive is rejected under
  plain, ``-O`` and ``-OO``.

Run with::

    python3 -m unittest scripts.tests.test_completion_count_optimization -v
"""

import ast
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROBE_PATH = Path(__file__).resolve().parents[1] / "probes" / "probe_completion_count.py"


def _run_probe(probe_path, extra_flags=(), extra_env=None):
    env = dict(os.environ)
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        [sys.executable, *extra_flags, str(probe_path)],
        capture_output=True,
        text=True,
        env=env,
        timeout=300,
    )


def _corrupted_copy(source, old, new, tmpdir):
    if old not in source:
        raise ValueError(f"corruption anchor not found in probe: {old!r}")
    path = Path(tmpdir) / "probe_corrupted.py"
    path.write_text(source.replace(old, new, 1), encoding="utf-8")
    return path


class TestCompletionCountOptimization(unittest.TestCase):
    def test_no_bare_assert_in_probe(self):
        tree = ast.parse(PROBE_PATH.read_text(encoding="utf-8"))
        bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(bare_asserts, [])

    def test_probe_output_identical_across_optimization_modes(self):
        runs = [
            ("no flags", _run_probe(PROBE_PATH)),
            ("-O", _run_probe(PROBE_PATH, ("-O",))),
            ("-OO", _run_probe(PROBE_PATH, ("-OO",))),
            ("PYTHONOPTIMIZE=1", _run_probe(PROBE_PATH, extra_env={"PYTHONOPTIMIZE": "1"})),
        ]
        for label, result in runs:
            with self.subTest(mode=label):
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("m <= 4806", result.stdout)
        outputs = {result.stdout for _, result in runs}
        self.assertEqual(len(outputs), 1, "probe stdout differs across optimization modes")

    def test_moved_bound_corruption_rejected_in_all_modes(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            corrupted = _corrupted_copy(source, "E0 = 377420252", "E0 = 377421252", tmpdir)
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(mode=" ".join(flags) or "plain"):
                    result = _run_probe(corrupted, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("m <=", result.stdout)
                    self.assertIn("AssertionError", result.stderr)

    def test_nonpositive_margin_corruption_rejected_in_all_modes(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            corrupted = _corrupted_copy(source, "E0 = 377420252", "E0 = 376420252", tmpdir)
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(mode=" ".join(flags) or "plain"):
                    result = _run_probe(corrupted, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("m <=", result.stdout)
                    self.assertIn("margin is not positive", result.stderr)


if __name__ == "__main__":
    unittest.main()
