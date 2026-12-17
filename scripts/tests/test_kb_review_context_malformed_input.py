"""Missing/malformed generated JSON must refuse cleanly, not traceback.

`load_json` named a non-object payload, but a missing citations file or
invalid JSON crashed `main` with a FileNotFoundError/JSONDecodeError
traceback instead of naming the input to regenerate.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "review_context.py"


class MalformedInputTests(unittest.TestCase):
    def run_context(self, citations: Path, references: Path):
        return subprocess.run(
            [sys.executable, str(SCRIPT),
             "--citations-json", str(citations),
             "--references-json", str(references)],
            capture_output=True, text=True)

    def test_missing_citations_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            references = Path(tmp) / "references.json"
            references.write_text('{"entries": {}}', encoding="utf-8")
            result = self.run_context(Path(tmp) / "nope.json", references)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn("nope.json", result.stderr)

    def test_malformed_nested_records_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            citations = Path(tmp) / "citations.json"
            references = Path(tmp) / "references.json"
            for files, entries, marker in [
                    ('{"files": {"A.lean": [true]}}', '{"entries": {}}', citations),
                    ('{"files": {}}', '{"entries": {"K": 1}}', references),
                    ("[" * 2000 + "]" * 2000, '{"entries": {}}', citations)]:
                with self.subTest(filename=marker):
                    citations.write_text(files, encoding="utf-8")
                    references.write_text(entries, encoding="utf-8")
                    result = self.run_context(citations, references)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertIn(marker.name, result.stderr)

    def test_invalid_json_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            citations = Path(tmp) / "citations.json"
            citations.write_text("not json", encoding="utf-8")
            references = Path(tmp) / "references.json"
            references.write_text('{"entries": {}}', encoding="utf-8")
            result = self.run_context(citations, references)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn("citations.json", result.stderr)


if __name__ == "__main__":
    unittest.main()
