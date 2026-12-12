#!/usr/bin/env python3
"""extract_declarations must not write the catalog over a Lean source.

`--out ArkLib/Foo.lean` replaced that source file with the JSON
catalog and exited 0. The sibling kb generators refuse to clobber
their inputs; the declaration catalog's input is the Lean tree.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"
SOURCE = "theorem foo : True := trivial\n"


class ExtractOutClobbersSourceTests(unittest.TestCase):
    def run_cli(self, root, out):
        lean = root / "ArkLib"
        lean.mkdir(exist_ok=True)
        if not (lean / "Foo.lean").exists():
            (lean / "Foo.lean").write_text(SOURCE, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(KB / "extract_declarations.py"),
             "--root", str(lean), "--out", str(out)],
            capture_output=True, text=True)

    def test_out_over_lean_source_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = self.run_cli(root, root / "ArkLib" / "Foo.lean")
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(
                (root / "ArkLib" / "Foo.lean").read_text(encoding="utf-8"),
                SOURCE)

    def test_catalog_hard_link_cannot_destroy_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "ArkLib" / "Foo.lean"
            source.parent.mkdir()
            source.write_text(SOURCE, encoding="utf-8")
            alias = root / "output.json"
            alias.hardlink_to(source)
            result = self.run_cli(root, alias)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(source.read_text(encoding="utf-8"), SOURCE)

    def test_distinct_out_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "declarations.json"
            result = self.run_cli(root, out)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(out.is_file())


if __name__ == "__main__":
    unittest.main()
