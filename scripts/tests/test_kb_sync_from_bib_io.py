"""sync_from_bib I/O failures must refuse cleanly, not traceback.

A missing `--bib` crashed with FileNotFoundError and a directory
squatting on `--output` crashed with IsADirectoryError from write_json.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "sync_from_bib.py"


class SyncIoTests(unittest.TestCase):
    def run_sync(self, bib: Path, output: Path):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--bib", str(bib),
             "--output", str(output)],
            capture_output=True, text=True)

    def test_missing_bib_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = self.run_sync(Path(tmp) / "nope.bib",
                                   Path(tmp) / "out.json")
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn("nope.bib", result.stderr)

    def test_linked_output_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "refs.bib"
            bib.write_text("@article{k, title={T}}\n", encoding="utf-8")
            output = Path(tmp) / "out"
            source = Path(tmp) / "source"
            source.write_text("keep")
            output.symlink_to(output)
            result = self.run_sync(bib, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("Traceback", result.stderr)
            output.unlink()
            output.hardlink_to(source)
            self.assertNotEqual(self.run_sync(bib, output).returncode, 0)
            self.assertEqual(source.read_text(), "keep")

    def test_squatted_output_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "refs.bib"
            bib.write_text("@article{k, title={T}}\n", encoding="utf-8")
            output = Path(tmp) / "outdir"
            output.mkdir()
            result = self.run_sync(bib, output)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
