#!/usr/bin/env python3
"""A catalog root with no Lean files must fail, not write an empty catalog.

``main`` refused missing roots, but an existing wrong root -- an empty
directory, or a non-Lean file -- scanned zero files and still wrote an
empty declarations catalog with a success exit, indistinguishable from
a fresh run and ready to replace the committed catalog.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as ed


class CatalogEmptyRootTests(unittest.TestCase):
    def run_main(self, root, output):
        argv = ["extract_declarations.py", "--root", str(root),
                "--out", str(output)]
        with mock.patch.object(sys, "argv", argv):
            return ed.main()

    def test_empty_directory_root_is_refused_and_nothing_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "empty"
            root.mkdir()
            output = Path(tmp) / "decls.json"
            with self.assertRaises(SystemExit) as caught:
                self.run_main(root, output)
            self.assertIn("no Lean files", str(caught.exception))
            self.assertFalse(output.exists())

    def test_non_lean_file_root_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "README.md"
            root.write_text("hi\n", encoding="utf-8")
            output = Path(tmp) / "decls.json"
            with self.assertRaises(SystemExit):
                self.run_main(root, output)
            self.assertFalse(output.exists())

    def test_root_with_lean_file_still_catalogues(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "src"
            root.mkdir()
            (root / "A.lean").write_text("def foo : Nat := 1\n",
                                         encoding="utf-8")
            output = Path(tmp) / "decls.json"
            self.assertEqual(self.run_main(root, output), 0)
            payload = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(len(payload["files"]), 1)


if __name__ == "__main__":
    unittest.main()
