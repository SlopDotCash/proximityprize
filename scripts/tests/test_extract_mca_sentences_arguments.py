"""Argument validation for the MCA sentence extractor.

No input files exited 0 with no output, and a missing file after a good one printed partial results before tracebacking."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/mca_threshold_law/extract_mca_sentences.py"


class ExtractMcaSentencesArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            good = Path(d) / "a.md"
            good.write_text("The first bad scalar is 3.\n", encoding="utf-8")
            self.assert_refused(cwd=d)
            result = self.assert_refused(str(good), str(Path(d) / "missing.md"), cwd=d)
            self.assertEqual(result.stdout, "")

    def test_valid_extraction_still_works(self):
        with tempfile.TemporaryDirectory() as d:
            good = Path(d) / "a.md"
            good.write_text("The first bad scalar is 3. Unrelated prose.\n", encoding="utf-8")
            result = self.run_probe(str(good), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("first bad scalar is 3", result.stdout)


if __name__ == "__main__":
    unittest.main()
