"""The declaration catalog records declare_syntax_cat categories.

``declare_syntax_cat protocolLine`` (ArkLib/Interactive/Choreo/
Notation.lean) names a real syntax category other declarations cite,
but the kind was not in the declaration pattern, so it was missing
from declarations.json.
"""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
sys.path.insert(0, str(SCRIPTS_DIR))
import extract_declarations  # noqa: E402


class DeclareSyntaxCatTests(unittest.TestCase):
    def declarations(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_syntax_cat_catalogued(self):
        decls = self.declarations(
            "declare_syntax_cat protocolLine (behavior := both)\n"
            "theorem bar : True := trivial\n")
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls],
            [("declare_syntax_cat", "protocolLine"), ("theorem", "bar")])

    def test_syntax_cat_keeps_namespace(self):
        decls = self.declarations(
            "namespace Foo\n"
            "declare_syntax_cat myCat\n"
            "end Foo\n")
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["name"], "Foo.myCat")
        self.assertEqual(decls[0]["namespace"], "Foo")
        self.assertEqual(decls[0]["short_name"], "myCat")

    def test_ordinary_declarations_unchanged(self):
        decls = self.declarations("def foo : Nat := 1\n")
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls], [("def", "foo")])


if __name__ == "__main__":
    unittest.main()
