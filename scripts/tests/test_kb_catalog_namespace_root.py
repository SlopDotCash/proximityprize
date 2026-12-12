import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


def decls(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "X.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["kind"], d["name"], d["namespace"]) for d in parse_file(path)]


class NamespaceRootTests(unittest.TestCase):
    def test_top_level_root_namespace(self):
        self.assertEqual(
            decls("namespace _root_.Foo\ntheorem bar : True := trivial\nend Foo\n"),
            [("theorem", "Foo.bar", "Foo")],
        )

    def test_nested_root_stays_literal(self):
        self.assertEqual(
            decls("namespace Bar\nnamespace _root_.Foo\n"
                  "theorem bar : True := trivial\n"),
            [("theorem", "Bar._root_.Foo.bar", "Bar._root_.Foo")],
        )

    def test_plain_namespace_unchanged(self):
        self.assertEqual(
            decls("namespace Foo\ntheorem bar : True := trivial\nend Foo\n"),
            [("theorem", "Foo.bar", "Foo")],
        )


if __name__ == "__main__":
    unittest.main()
