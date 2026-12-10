"""Optimization-mode regression tests for the full-scale incidence cores probe.

Bare ``assert`` statements are compiled out by ``python -O`` / ``-OO``, so a
probe that guards its certificate with ``assert`` would silently print the
production/finite ledgers with exit 0 under optimization even when a guard
fails. The sibling incidence probes (``probe_incidence_triple_budget.py``,
``probe_sponsor_finite_audit.py``) already route every guard through a
``_require``/``require`` helper for exactly this reason; these tests pin
``scripts/probes/probe_incidence_full_scale_cores.py`` (run by the
sponsor-finite workflow) to the same fail-closed behaviour:

* the probe contains no bare ``assert`` statements at all;
* the probe exits 0 and prints byte-identical stdout with no flags, ``-O``,
  ``-OO`` and ``PYTHONOPTIMIZE=1``;
* a corrupted budget-excess guard is rejected under plain, ``-O`` and ``-OO``;
* a corrupted generator-order guard is rejected under plain, ``-O`` and ``-OO``.

Run with::

    python3 -m unittest scripts.tests.test_incidence_full_scale_cores_optimization -v
"""

import ast
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROBE_PATH = (
    Path(__file__).resolve().parents[1]
    / "probes"
    / "probe_incidence_full_scale_cores.py"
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


class TestIncidenceFullScaleCoresOptimization(unittest.TestCase):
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
                payload = json.loads(result.stdout)
                self.assertEqual(
                    [row["budget_excess"] for row in payload["production"]], [5, 12]
                )
                self.assertEqual([row["s"] for row in payload["finite"]], [3, 5])
        outputs = {result.stdout for _, result in runs}
        self.assertEqual(len(outputs), 1, "probe stdout differs across optimization modes")

    def test_budget_excess_corruption_rejected_in_all_modes(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            corrupted = _corrupted_copy(
                source,
                "results[0]['budget_excess']==5",
                "results[0]['budget_excess']==999",
                tmpdir,
            )
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(mode=" ".join(flags) or "plain"):
                    result = _run_probe(corrupted, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("budget_excess", result.stdout)
                    self.assertIn("AssertionError", result.stderr)

    def test_generator_corruption_rejected_in_all_modes(self):
        source = PROBE_PATH.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            corrupted = _corrupted_copy(
                source,
                "303645430271030343624574566109998498685964493478",
                "303645430271030343624574566109998498685964493479",
                tmpdir,
            )
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(mode=" ".join(flags) or "plain"):
                    result = _run_probe(corrupted, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("budget_excess", result.stdout)
                    self.assertIn("AssertionError", result.stderr)


if __name__ == "__main__":
    unittest.main()
