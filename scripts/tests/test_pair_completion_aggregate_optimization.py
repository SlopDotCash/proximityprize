"""Optimization-mode regression tests for the pair-completion aggregate probe.

Bare ``assert`` statements are compiled out by ``python -O`` / ``-OO``, so a
probe that guards a certificate with ``assert`` would silently print a
negative slack (an aggregation that does not clear 30 percent) with exit 0
under optimization. These tests pin the probe at
``scripts/probes/probe_pair_completion_aggregate.py`` (run by the
pair-completion-aggregate workflow's arithmetic job) to fail closed in every
optimization mode:

* the probe contains no bare ``assert`` statements at all;
* the probe exits 0 and prints byte-identical stdout with no flags, ``-O``,
  ``-OO`` and ``PYTHONOPTIMIZE=1``;
* a ``K`` corruption that makes the aggregation miss 30 percent is rejected
  under plain, ``-O`` and ``-OO``;
* a tight-``K`` corruption that breaks the margin ordering is rejected under
  plain, ``-O`` and ``-OO``.

Run with::

    python3 -m unittest scripts.tests.test_pair_completion_aggregate_optimization -v
"""

import ast
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROBE_PATH = (
    Path(__file__).resolve().parents[1] / "probes" / "probe_pair_completion_aggregate.py"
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
        timeout=300,
    )


def _corrupted_copy(source, old, new, tmpdir):
    if old not in source:
        raise ValueError(f"corruption anchor not found in probe: {old!r}")
    path = Path(tmpdir) / "probe_corrupted.py"
    path.write_text(source.replace(old, new, 1), encoding="utf-8")
    return path


class TestPairCompletionAggregateOptimization(unittest.TestCase):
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
                self.assertIn("slack = 2122225998801125423693046", result.stdout)
        outputs = {result.stdout for _, result in runs}
        self.assertEqual(len(outputs), 1, "probe stdout differs across optimization modes")

    def test_missed_target_corruption_rejected_in_all_modes(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            # K = b - 2 leaves zero long completions per pair: rhs = 0 < lhs.
            corrupted = _corrupted_copy(source, "K = 4809", "K = 1073741823", tmpdir)
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(mode=" ".join(flags) or "plain"):
                    result = _run_probe(corrupted, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("does not clear 30 percent", result.stderr)

    def test_tight_margin_ordering_corruption_rejected_in_all_modes(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            corrupted = _corrupted_copy(
                source, "(B - 2 - 4806)", "(B - 2 - 999999999)", tmpdir
            )
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(mode=" ".join(flags) or "plain"):
                    result = _run_probe(corrupted, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("AssertionError", result.stderr)


if __name__ == "__main__":
    unittest.main()
