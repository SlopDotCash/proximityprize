#!/usr/bin/env python3
"""extract_lean_citations must refuse a .lean --output anywhere.

The existing guard refused a `.lean` output only under a scanned
root. The default root is `ArkLib/`, so `--output ArkLib.lean` (the
top-level module) or `scripts/AxiomSweep.lean` passed and was
replaced with the citation-map JSON. The sibling
extract_declarations.py already refuses any `.lean` output.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"


class CitationsLeanOutputOutsideRootTests(unittest.TestCase):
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

    def test_existing_lean_outside_root_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            top = root / "ArkLib.lean"
            top.write_text("import ArkLib.Foo\n", encoding="utf-8")
            result = self.run_cli(root, top)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(top.read_text(encoding="utf-8"),
                             "import ArkLib.Foo\n")

    def test_new_uppercase_lean_outside_root_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "Generated.LEAN"
            result = self.run_cli(root, output)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())

    def test_symlink_to_lean_outside_root_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            top = root / "ArkLib.lean"
            top.write_text("import ArkLib.Foo\n", encoding="utf-8")
            alias = root / "alias.json"
            try:
                alias.symlink_to(top)
            except OSError:
                self.skipTest("symlinks unavailable")
            result = self.run_cli(root, alias)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(top.read_text(encoding="utf-8"),
                             "import ArkLib.Foo\n")

    def test_distinct_json_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "lean-citations.json"
            result = self.run_cli(root, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
