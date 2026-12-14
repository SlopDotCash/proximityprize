"""A quoted declaration name may sit directly against its keyword.

Lean accepts ``def«foo»`` and ``namespace«Foo»`` (the escaped component
is its own token, as in ``import«ArkLib»``), but the command splitter
required whitespace, a colon, or end-of-line after the keyword, so a
glued declaration was swallowed into the previous command and a glued
namespace never opened its scope.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as ex

SOURCE = (
    "namespace«Foo»\n"
    "def«bar» : Nat := 1\n"
    "theorem«baz» : True := trivial\n"
    "end«Foo»\n"
    "public def«qux» : Nat := 2\n"
)


class GluedQuotedDeclarationTests(unittest.TestCase):
    def test_glued_commands_are_recognised(self):
        commands = ex.parse_commands(SOURCE)
        self.assertEqual(
            [c.kind for c in commands],
            ["namespace", "def", "theorem", "end", "def"],
        )
        self.assertEqual(commands[1].full_name, "Foo.bar")
        self.assertEqual(commands[2].full_name, "Foo.baz")
        self.assertEqual(commands[4].full_name, "qux")
        self.assertTrue(commands[4].public)

    def test_glued_names_are_declaration_names(self):
        self.assertEqual(
            ex.declaration_names(SOURCE), {"Foo.bar", "Foo.baz", "qux"})

    def test_plain_identifier_is_not_split(self):
        commands = ex.parse_commands("def foo : Nat := 1\n", strict=False)
        self.assertEqual([(c.kind, c.name) for c in commands], [("def", "foo")])


if __name__ == "__main__":
    unittest.main()
