"""Optimization-mode regression tests for the multiline rank-kernel probes.

Bare ``assert`` statements are compiled out by ``python -O`` / ``-OO``, so a
probe that guards a certificate with ``assert`` would silently print a wrong
bound with exit 0 under optimization. These tests pin both probes run by the
multiline-rank-kernel workflow
(``scripts/probes/probe_multiline_pair_difference_cap.py`` and
``scripts/probes/probe_multiline_triple_anchor.py``) to fail closed in every
optimization mode, mirroring the completion-count and incidence probes:

* neither probe contains a bare ``assert`` statement;
* each probe exits 0 and prints byte-identical stdout with no flags, ``-O``,
  ``-OO`` and ``PYTHONOPTIMIZE=1``;
* an error-budget corruption (``t = 300000000``) that breaks the guarded
  bound is rejected under plain, ``-O`` and ``-OO`` without printing the
  certificate.

Run with::

    python3 -m unittest scripts.tests.test_multiline_probe_optimization -v
"""

import ast
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROBES = Path(__file__).resolve().parents[1] / "probes"
PAIR_CAP = PROBES / "probe_multiline_pair_difference_cap.py"
TRIPLE_ANCHOR = PROBES / "probe_multiline_triple_anchor.py"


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


class TestMultilineProbeOptimization(unittest.TestCase):
    def test_no_bare_assert_in_probes(self):
        for probe in (PAIR_CAP, TRIPLE_ANCHOR):
            with self.subTest(probe=probe.name):
                tree = ast.parse(probe.read_text(encoding="utf-8"))
                bare = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                self.assertEqual(bare, [])

    def test_probe_output_identical_across_optimization_modes(self):
        for probe, marker in (
            (PAIR_CAP, '"maximum_three_head_pencils": 6'),
            (TRIPLE_ANCHOR, '"no_triple_lines_in_overbudget_family": true'),
        ):
            with self.subTest(probe=probe.name):
                runs = [
                    ("no flags", _run_probe(probe)),
                    ("-O", _run_probe(probe, ("-O",))),
                    ("-OO", _run_probe(probe, ("-OO",))),
                    ("PYTHONOPTIMIZE=1",
                     _run_probe(probe, extra_env={"PYTHONOPTIMIZE": "1"})),
                ]
                for label, result in runs:
                    with self.subTest(mode=label):
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertIn(marker, result.stdout)
                outputs = {result.stdout for _, result in runs}
                self.assertEqual(len(outputs), 1,
                                 "probe stdout differs across optimization modes")

    def test_error_budget_corruption_rejected_in_all_modes(self):
        for probe in (PAIR_CAP, TRIPLE_ANCHOR):
            with self.subTest(probe=probe.name):
                source = probe.read_text(encoding="utf-8")
                self.assertIn("t = 221512374", source)
                with tempfile.TemporaryDirectory() as tmpdir:
                    corrupted = Path(tmpdir) / probe.name
                    corrupted.write_text(
                        source.replace("t = 221512374", "t = 300000000", 1),
                        encoding="utf-8")
                    for flags in ((), ("-O",), ("-OO",)):
                        with self.subTest(mode=" ".join(flags) or "plain"):
                            result = _run_probe(corrupted, flags)
                            self.assertNotEqual(result.returncode, 0)
                            self.assertNotIn("error_budget", result.stdout)
                            self.assertIn("AssertionError", result.stderr)


if __name__ == "__main__":
    unittest.main()
