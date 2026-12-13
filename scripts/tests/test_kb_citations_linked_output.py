#!/usr/bin/env python3
"""extract_lean_citations must refuse a symlinked --output.

The CLI resolved --output before writing, so a symlink there was
followed and its target overwritten -- a file the caller never named
-- and a dangling symlink silently created its target elsewhere. The
sibling kb generators (sync_from_bib, extract_declarations,
find_dedup_candidates) already refuse a linked output.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"


class CitationsLinkedOutputTests(unittest.TestCase):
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

    def test_symlinked_output_refused_and_target_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "keep.json"
            target.write_text("keep", encoding="utf-8")
            output = root / "lean-citations.json"
            output.symlink_to(target)
            result = self.run_cli(root, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(target.read_text(encoding="utf-8"), "keep")

    def test_dangling_symlinked_output_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "elsewhere.json"
            output = root / "lean-citations.json"
            output.symlink_to(target)
            result = self.run_cli(root, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("Traceback", result.stderr)
            self.assertFalse(target.exists())

    def test_distinct_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "lean-citations.json"
            result = self.run_cli(root, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.is_file())
            self.assertFalse(output.is_symlink())


if __name__ == "__main__":
    unittest.main()
