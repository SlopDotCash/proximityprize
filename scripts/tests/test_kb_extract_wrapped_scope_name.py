"""A scope name wrapped onto the next line still opens and closes its scope.

`NAMESPACE_RE` required the name on the `namespace` line itself and
`SECTION_RE`/`END_RE` only read a same-line label, although a wrapped
declaration name was already handled. `namespace` followed by
`Foo.Bar` therefore catalogued every declaration inside it at the
root, a wrapped section label made its `end S` pop through the
enclosing namespace, and a wrapped compound `end` popped only the
innermost scope.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_declarations


class WrappedScopeNameTests(unittest.TestCase):
    def names(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return [decl["name"] for decl in extract_declarations.parse_file(path)]

    def test_wrapped_namespace_name(self):
        self.assertEqual(
            self.names(
                "namespace\n"
                "  Foo.Bar\n"
                "def inner := 1\n"
                "end Bar\n"
                "def outer := 2\n"
                "end Foo\n"
                "def root := 3\n"
            ),
            ["Foo.Bar.inner", "Foo.outer", "root"],
        )

    def test_wrapped_section_name_keeps_namespace(self):
        self.assertEqual(
            self.names(
                "namespace Foo\n"
                "section\n"
                "  S\n"
                "def inner := 1\n"
                "end S\n"
                "def outer := 2\n"
                "end Foo\n"
            ),
            ["Foo.inner", "Foo.outer"],
        )

    def test_wrapped_compound_end_name(self):
        self.assertEqual(
            self.names(
                "namespace Foo.Bar\n"
                "def inner := 1\n"
                "end\n"
                "  Foo.Bar\n"
                "def root := 2\n"
            ),
            ["Foo.Bar.inner", "root"],
        )

    def test_bare_section_and_end_still_work(self):
        self.assertEqual(
            self.names(
                "namespace Foo\n"
                "section\n"
                "def inner := 1\n"
                "end\n"
                "def outer := 2\n"
                "end Foo\n"
            ),
            ["Foo.inner", "Foo.outer"],
        )


if __name__ == "__main__":
    unittest.main()
