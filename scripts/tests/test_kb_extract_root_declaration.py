#!/usr/bin/env python3
"""A `_root_.`-prefixed declaration name escapes the enclosing namespace.

Lean: inside `namespace Foo`, `def _root_.bar` declares root-level `bar`
and `def _root_.Baz.qux` declares `Baz.qux` (verified with the repo
toolchain). The corpus uses this (e.g.
`theorem _root_.Matrix.neqCols_eq_disagreementCols_transpose`), but the
catalog recorded `Foo._root_.bar` / `Foo._root_.Baz.qux` — names that do
not exist — so dedup grouping and name lookup miss the real declaration.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class RootDeclarationTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_root_prefixed_names_escape_namespace(self):
        decls = self.parse(
            "namespace Foo\n"
            "def _root_.bar := 1\n"
            "theorem _root_.Baz.qux : True := trivial\n"
            "def local := 2\n"
            "end Foo\n")
        self.assertEqual(
            [(d["name"], d["namespace"], d["short_name"]) for d in decls],
            [("bar", "", "bar"),
             ("Baz.qux", "Baz", "qux"),
             ("Foo.local", "Foo", "local")])


if __name__ == "__main__":
    unittest.main()
