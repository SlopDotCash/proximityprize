"""kb lint must refuse duplicate keys in the generated JSON indexes.

Plain ``json.loads`` keeps the last duplicate silently, so a
references.json / lean-citations.json carrying two ``entries``/``keys``
objects linted against whichever happened to come last, while the other
readers of these files refuse duplicate keys.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "lint.py"


class DuplicateGeneratedKeysTests(unittest.TestCase):
    def run_lint(self, references_text, citations_text):
        with tempfile.TemporaryDirectory() as tmp:
            references = Path(tmp) / "references.json"
            citations = Path(tmp) / "lean-citations.json"
            references.write_text(references_text, encoding="utf-8")
            citations.write_text(citations_text, encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), "--use-generated-indexes",
                 "--references-json", str(references),
                 "--citations-json", str(citations)],
                capture_output=True, text=True)

    def test_duplicate_entries_key_is_refused_cleanly(self):
        result = self.run_lint(
            '{"entries": {"a": {}}, "entries": {"b": {}}}',
            '{"keys": {}}')
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("duplicate key", result.stderr)

    def test_duplicate_cited_keys_key_is_refused_cleanly(self):
        result = self.run_lint(
            '{"entries": {}}',
            '{"keys": {"a": []}, "keys": {"b": []}}')
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("duplicate key", result.stderr)


if __name__ == "__main__":
    unittest.main()
