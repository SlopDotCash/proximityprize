#!/usr/bin/env python3
"""extract_lean_citations must refuse a .bib --output anywhere.

The input guard only refuses overwriting the exact --bib file, and
the suffix guard only refused `.lean`, so `--output other.bib`
replaced an unrelated bibliography with the citation-map JSON. The
sibling sync_from_bib.py already refuses both `.lean` and `.bib`
outputs.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"


class CitationsBibOutputTests(unittest.TestCase):
    def run_cli(self, root, output):
        lean = root / "ArkLib"
        lean.mkdir(exist_ok=True)
        source = lean / "Foo.lean"
        if not source.exists():
            source.write_text("-- [Smith2020]\n", encoding="utf-8")
        refs = root / "references.json"
        if not refs.exists():
            refs.write_text('{"entries": {"Smith2020": {}}}', encoding="utf-8")
        bib = root / "references.bib"
        if not bib.exists():
            bib.write_text("@misc{Smith2020, title={A}}\n", encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(KB / "extract_lean_citations.py"),
             "--lean-root", str(lean),
             "--references-json", str(refs),
             "--bib", str(bib),
             "--output", str(output)],
            capture_output=True, text=True)

    def test_existing_unrelated_bib_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            other = root / "other.bib"
            other.write_text("@misc{Jones2021, title={B}}\n", encoding="utf-8")
            result = self.run_cli(root, other)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(other.read_text(encoding="utf-8"),
                             "@misc{Jones2021, title={B}}\n")

    def test_new_uppercase_bib_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "Generated.BIB"
            result = self.run_cli(root, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())

    def test_distinct_json_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "lean-citations.json"
            result = self.run_cli(root, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
