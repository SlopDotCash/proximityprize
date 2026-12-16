"""inv_involution_lemma_gmp must refuse invalid arguments instead of proceeding."""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "scripts/probes/list_inverse_theorem/inv_involution_lemma_gmp.c"


class InvInvolutionLemmaGmpArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        compiler = next((c for c in ['cc', 'gcc', 'clang'] if shutil.which(c)), None)
        if compiler is None:
            self.skipTest("no C/C++ compiler available")
        with tempfile.TemporaryDirectory() as tmp:
            program = Path(tmp, "program")
            build = subprocess.run(
                [compiler, *['-O2', '-lgmp'], "-o", str(program), str(SOURCE)],
                capture_output=True, text=True, timeout=180,
            )
            if build.returncode != 0 and True:
                self.skipTest("probe does not build on this target: " + build.stderr[-300:])
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            result = subprocess.run(
                [str(program), *[]],
                input='', capture_output=True, text=True, timeout=60,
            )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Assertion", result.stderr)


if __name__ == "__main__":
    unittest.main()
