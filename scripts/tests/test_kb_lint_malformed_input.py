"""Missing/malformed kb lint inputs must refuse cleanly, not traceback.

`lint.py --bib missing.bib` crashed with FileNotFoundError and
`--use-generated-indexes` with invalid JSON crashed with
JSONDecodeError, instead of naming the input to fix/regenerate.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "lint.py"


class MalformedInputTests(unittest.TestCase):
    def test_missing_bib_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--bib",
                 str(Path(tmp) / "nope.bib")],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn("nope.bib", result.stderr)

    def test_invalid_references_json_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            references = Path(tmp) / "references.json"
            references.write_text("not json", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--use-generated-indexes",
                 "--references-json", str(references)],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
