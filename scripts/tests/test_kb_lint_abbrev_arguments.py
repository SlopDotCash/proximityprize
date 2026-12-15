"""The kb lint must refuse abbreviated option spellings."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/lint.py"


class KbLintAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused_before_loading(self):
        with tempfile.TemporaryDirectory() as directory:
            references_path = Path(directory) / "references.json"
            references_path.write_text("{not json", encoding="utf-8")
            references = str(references_path)
            citations = str(Path(directory) / "citations.json")
            exact = ["--references-json", references,
                     "--citations-json", citations,
                     "--use-generated-indexes"]
            for abbreviated in (
                ["--refer", references, "--citations-json", citations,
                 "--use-generated-indexes"],
                ["--references-json", references, "--cit", citations,
                 "--use-generated-indexes"],
                ["--references-json", references,
                 "--citations-json", citations, "--use-gen"],
                [*exact, "--stric"],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_script(*abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("Cannot load kb lint inputs",
                                     result.stdout + result.stderr)

    def test_exact_options_still_parse(self):
        with tempfile.TemporaryDirectory() as directory:
            references = Path(directory) / "references.json"
            references.write_text("{not json", encoding="utf-8")
            result = self.run_script(
                "--references-json", str(references),
                "--citations-json", str(Path(directory) / "citations.json"),
                "--use-generated-indexes")
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("Cannot load kb lint inputs",
                          result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
