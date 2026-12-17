#!/usr/bin/env python3
"""extract_lean_citations must not write over its inputs.

`--output` pointing at the references.json it read keys from (or
the fallback .bib) replaced that input with the citation map and
exited 0 -- the clobber sync_from_bib and the dedup report already
refuse for their own inputs.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"


class CitationsOutputClobbersInputTests(unittest.TestCase):
    def run_cli(self, root, output):
        lean = root / "ArkLib"
        lean.mkdir(exist_ok=True)
        (lean / "Foo.lean").write_text("-- [Smith2020]\n", encoding="utf-8")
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

    def test_output_over_references_json_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = self.run_cli(root, root / "references.json")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Smith2020",
                          (root / "references.json").read_text(encoding="utf-8"))

    def test_output_over_bib_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = self.run_cli(root, root / "references.bib")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("@misc",
                          (root / "references.bib").read_text(encoding="utf-8"))

    def test_distinct_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "lean-citations.json"
            result = self.run_cli(root, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
