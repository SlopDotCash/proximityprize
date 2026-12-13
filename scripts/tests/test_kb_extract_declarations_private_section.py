import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_declarations


class PrivateSectionTests(unittest.TestCase):
    def names(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return [decl["name"] for decl in extract_declarations.parse_file(path)]

    def test_private_section_end_does_not_pop_namespace(self):
        source = (
            "namespace Foo\n"
            "private section Bar\n"
            "def inner := 1\n"
            "end Bar\n"
            "def outer := 2\n"
            "end Foo\n"
            "def root := 3\n"
        )
        self.assertEqual(self.names(source), ["Foo.inner", "Foo.outer", "root"])

    def test_public_section_end_does_not_pop_namespace(self):
        source = (
            "namespace Foo\n"
            "public section Bar\n"
            "def inner := 1\n"
            "end Bar\n"
            "def outer := 2\n"
            "end Foo\n"
            "def root := 3\n"
        )
        self.assertEqual(self.names(source), ["Foo.inner", "Foo.outer", "root"])


if __name__ == "__main__":
    unittest.main()
