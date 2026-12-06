"""Compound namespaces close one component at a time or all at once."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_declarations


class CompoundNamespaceTests(unittest.TestCase):
    def names(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return [decl["name"] for decl in extract_declarations.parse_file(path)]

    def test_end_last_component_leaves_outer_namespace(self):
        source = (
            "namespace Foo.Bar\n"
            "def inner := 1\n"
            "end Bar\n"
            "def outer := 2\n"
            "end Foo\n"
            "def root := 3\n"
        )
        self.assertEqual(self.names(source), ["Foo.Bar.inner", "Foo.outer", "root"])

    def test_end_compound_name_closes_both_components(self):
        source = (
            "namespace Foo.Bar\n"
            "def inner := 1\n"
            "end Foo.Bar\n"
            "def root := 2\n"
        )
        self.assertEqual(self.names(source), ["Foo.Bar.inner", "root"])


if __name__ == "__main__":
    unittest.main()
