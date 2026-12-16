"""small_prime_pencil_census_plain must refuse invalid arguments instead of proceeding."""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "scripts/probes/probe_small_prime_pencil_census.cpp"


class SmallPrimePencilCensusPlainArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        compiler = next((c for c in ['c++', 'g++', 'clang++'] if shutil.which(c)), None)
        if compiler is None:
            self.skipTest("no C/C++ compiler available")
        with tempfile.TemporaryDirectory() as tmp:
            program = Path(tmp, "program")
            build = subprocess.run(
                [compiler, *['-O2', '-std=c++20', '-pthread'], "-o", str(program), str(SOURCE), *[]],
                capture_output=True, text=True, timeout=180,
            )
            if build.returncode != 0 and False:
                self.skipTest("probe does not build on this target: " + build.stderr[-300:])
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            result = subprocess.run(
                [str(program), *['table', '+3', '1', '1']],
                input='', capture_output=True, text=True, timeout=60,
            )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Assertion", result.stderr)


if __name__ == "__main__":
    unittest.main()
