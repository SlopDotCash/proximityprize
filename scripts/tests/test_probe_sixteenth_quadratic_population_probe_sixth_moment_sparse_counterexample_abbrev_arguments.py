"""probe_sixteenth_quadratic_population and probe_sixth_moment_sparse_counterexample probes must refuse abbreviated option spellings."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = [ROOT / "scripts/probes/probe_sixteenth_quadratic_population.py", ROOT / "scripts/probes/probe_sixth_moment_sparse_counterexample.py"]


class ProbeSixteenthQuadraticPopulationProbeSixthMomentSparseCounterexampleAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, script, *args):
        return subprocess.run(
            [sys.executable, str(script), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_help_refused(self):
        for script in SCRIPTS:
            with self.subTest(script=script.name):
                result = self.run_script(script, "--hel")
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)

    def test_exact_help_still_works(self):
        for script in SCRIPTS:
            with self.subTest(script=script.name):
                result = self.run_script(script, "--help")
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("usage:", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
