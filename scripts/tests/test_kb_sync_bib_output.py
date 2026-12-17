from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
KB = SCRIPTS / "kb"

BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"
OTHER = "@misc{other2026, title = {Other}}\n"


class SyncBibOutputTests(unittest.TestCase):
    def run_sync(self, bib, output):
        return subprocess.run(
            [sys.executable, str(KB / "sync_from_bib.py"),
             "--bib", str(bib), "--output", str(output)],
            capture_output=True, text=True)

    def test_existing_other_bib_output_is_refused_and_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = Path(tmp) / "other.bib"
            output.write_text(OTHER, encoding="utf-8")
            result = self.run_sync(bib, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(output.read_text(encoding="utf-8"), OTHER)

    def test_new_bib_output_is_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            for name in ("other.bib", "other.BIB"):
                with self.subTest(name=name):
                    output = Path(tmp) / name
                    result = self.run_sync(bib, output)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(output.exists())

    def test_json_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = Path(tmp) / "references.json"
            result = self.run_sync(bib, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"count": 1', output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
