#!/usr/bin/env python3
"""extract_lean_citations must not write over a Lean source it scans.

`--output` pointing at a `.lean` file under a scanned root (directly
or through a symlink) replaced that source with the citation map and
exited 0; the existing guard only protected references.json/.bib.
A not-yet-existing `.lean` output inside a root would be scanned as
a source on the next run.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"


class CitationsOutputOverLeanSourceTests(unittest.TestCase):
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

    def test_output_over_lean_source_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = self.run_cli(root, root / "ArkLib" / "Foo.lean")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("[Smith2020]",
                          (root / "ArkLib" / "Foo.lean").read_text(encoding="utf-8"))

    def test_output_symlink_to_lean_source_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.run_cli(root, root / "lean-citations.json")
            alias = root / "alias.json"
            try:
                alias.symlink_to(root / "ArkLib" / "Foo.lean")
            except OSError:
                self.skipTest("symlinks unavailable")
            result = self.run_cli(root, alias)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("[Smith2020]",
                          (root / "ArkLib" / "Foo.lean").read_text(encoding="utf-8"))

    def test_output_hard_link_to_lean_source_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.run_cli(root, root / "lean-citations.json")
            alias = root / "alias.json"
            alias.hardlink_to(root / "ArkLib" / "Foo.lean")
            result = self.run_cli(root, alias)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("[Smith2020]", alias.read_text(encoding="utf-8"))

    def test_new_lean_output_inside_root_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "ArkLib" / "Generated.lean"
            result = self.run_cli(root, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())

    def test_distinct_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "lean-citations.json"
            result = self.run_cli(root, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
