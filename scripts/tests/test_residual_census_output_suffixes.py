"""Residual census outputs keep their kinds: JSON --out, Markdown wiki."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


class ResidualCensusOutputSuffixTests(unittest.TestCase):
    def run_census(self, root, out, wiki=None):
        (root / "ArkLib").mkdir(exist_ok=True)
        command = [sys.executable, str(SCRIPT), "--root", str(root),
                   "--out", str(out)]
        if wiki is not None:
            command += ["--wiki-out", str(wiki)]
        return subprocess.run(command, capture_output=True, text=True)

    def test_wrong_suffix_outputs_are_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "census",
                         "census.json.gz", "Foo.lean"):
                out = root / name
                out.write_text("keep me\n", encoding="utf-8")
                result = self.run_census(root, out)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(out.read_text(encoding="utf-8"),
                                 "keep me\n", name)
            for name in ("notes.txt", "ledger.json", "ledger",
                         "ledger.md.gz", "Foo.lean"):
                wiki = root / name
                wiki.write_text("keep me\n", encoding="utf-8")
                result = self.run_census(root, root / "census.json", wiki)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(wiki.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_and_markdown_outputs_still_write(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "census.JSON"
            wiki = root / "ledger.markdown"
            result = self.run_census(root, out, wiki)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn('"summary"', out.read_text(encoding="utf-8"))
            self.assertTrue(wiki.read_text(encoding="utf-8").strip())


if __name__ == "__main__":
    unittest.main()
