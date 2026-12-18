"""sync_from_bib must not write the JSON export over a non-JSON file.

``--output`` already refused .lean/.bib targets and linked or
non-regular outputs, but a plain, unlinked Python source (or any other
non-JSON file) passed every check and was replaced with the generated
references JSON. The export is JSON, so only a .json target is valid.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
KB = SCRIPTS / "kb"

BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"
SOURCE = "def main():\n    return 0\n"


class SyncNonJsonOutputTests(unittest.TestCase):
    def run_sync(self, bib, output):
        return subprocess.run(
            [sys.executable, str(KB / "sync_from_bib.py"),
             "--bib", str(bib), "--output", str(output)],
            capture_output=True, text=True)

    def test_existing_python_output_is_refused_and_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = Path(tmp) / "common.py"
            output.write_text(SOURCE, encoding="utf-8")
            result = self.run_sync(bib, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(output.read_text(encoding="utf-8"), SOURCE)

    def test_new_non_json_outputs_are_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            for name in ("Foo.lean", "refs.bib", "notes.md", "references"):
                with self.subTest(name=name):
                    output = Path(tmp) / name
                    result = self.run_sync(bib, output)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(output.exists())

    def test_json_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            for name in ("references.json", "references.JSON"):
                with self.subTest(name=name):
                    output = Path(tmp) / name
                    result = self.run_sync(bib, output)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
