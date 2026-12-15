"""The downstream extension extractor must refuse abbreviated options."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/extract_downstream_extensions.py"


class ExtractDownstreamAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for abbreviated in (
                ["--sel"],
                ["--self"],
                ["--ro", directory, "--self-test"],
                ["--map", "mapping.json", "--self-test"],
                ["--prune-exac", "--self-test"],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_script(*abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("self-tests passed",
                                     result.stdout + result.stderr)

    def test_exact_self_test_still_works(self):
        result = self.run_script("--self-test")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("self-tests passed", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
