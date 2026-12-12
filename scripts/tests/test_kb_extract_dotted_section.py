#!/usr/bin/env python3
"""A dotted section name opens nested scopes closed one component at a time.

Lean accepts `section Bar.Baz` inside `namespace Foo`, closed by
`end Baz` then `end Bar` (verified with the repo toolchain: declarations
after each `end` are still `Foo.y` / `Foo.z`). The catalog pushed the
section as one stack entry labelled `Bar.Baz`, so `end Baz` matched
nothing and the end-walk popped the section *and* the enclosing
namespace — every later declaration in the file lost its `Foo.` prefix.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class DottedSectionTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_dotted_section_closes_per_component(self):
        decls = self.parse(
            "namespace Foo\n"
            "section Bar.Baz\n"
            "def x := 1\n"
            "end Baz\n"
            "def y := 2\n"
            "end Bar\n"
            "def z := 3\n"
            "end Foo\n")
        self.assertEqual([d["name"] for d in decls],
                         ["Foo.x", "Foo.y", "Foo.z"])

    def test_dotted_section_closed_by_full_name(self):
        decls = self.parse(
            "namespace Foo\n"
            "section Bar.Baz\n"
            "def x := 1\n"
            "end Bar.Baz\n"
            "def y := 2\n"
            "end Foo\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.x", "Foo.y"])


if __name__ == "__main__":
    unittest.main()
