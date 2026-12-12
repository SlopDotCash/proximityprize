"""The Carbon MCA curve probe must keep its guards under optimized Python.

Every certificate check in ``probe_carbon_mcagen_curves.py`` used to be a bare
``assert``, so ``python -O`` / ``-OO`` compiled the checks out and the probe
printed its ALL-OK line even for a corrupted rung.
"""
import ast
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_carbon_mcagen_curves.py"
OK_LINE = "probe_carbon_mcagen_curves: ALL 20 rungs, DEEP ceilings, and 4 N=8192 certs OK."


def run_probe(probe, *flags, env=None):
    return subprocess.run(
        [sys.executable, *flags, str(probe)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


class CarbonMcagenOptimizationTest(unittest.TestCase):
    def test_no_bare_assert_in_probe(self):
        tree = ast.parse(PROBE.read_text(encoding="utf-8"))
        bare = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(bare, [])

    def test_probe_passes_in_every_optimization_mode(self):
        for flags in ((), ("-O",), ("-OO",)):
            with self.subTest(flags=flags):
                completed = run_probe(PROBE, *flags)
                self.assertEqual(completed.returncode, 0, completed.stderr)
                self.assertEqual(completed.stdout.strip(), OK_LINE)
        env = {**os.environ, "PYTHONOPTIMIZE": "1"}
        completed = run_probe(PROBE, env=env)
        self.assertEqual(completed.returncode, 0, completed.stderr)
        self.assertEqual(completed.stdout.strip(), OK_LINE)

    def test_corrupted_rung_is_rejected_in_every_optimization_mode(self):
        source = PROBE.read_text(encoding="utf-8")
        original = "(536870912, 858993459, 1, 1, 2, 32)"
        self.assertIn(original, source)
        corrupted = source.replace(original, "(536870912, 858993459, 1, 1, 3, 32)", 1)
        with tempfile.TemporaryDirectory() as temp_dir:
            mutated = Path(temp_dir) / PROBE.name
            mutated.write_text(corrupted, encoding="utf-8")
            for flags in ((), ("-O",), ("-OO",)):
                with self.subTest(flags=flags):
                    completed = run_probe(mutated, *flags)
                    self.assertNotEqual(completed.returncode, 0)
                    self.assertNotIn("ALL 20 rungs", completed.stdout)


if __name__ == "__main__":
    unittest.main()
