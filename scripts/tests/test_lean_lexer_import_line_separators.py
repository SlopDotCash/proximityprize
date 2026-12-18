"""import_tokens must not split a quoted component on a line separator.

A «…» quoted name component may contain \f, \u2028, \u2029 or \x85.
str.splitlines() breaks on all of them, so an import of
``ArkLib.Research.«Foo\u2028Bar»`` was truncated to ``ArkLib.Research``
with a fragment import invented from ``Bar»``, later line numbers
shifted, and a fragment spelling a command word (``theorem»``) ended
the import list early, hiding the research import after it.
"""
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import lean_lexer


class ImportLineSeparatorTest(unittest.TestCase):
    def test_quoted_component_separator_is_not_a_line_break(self):
        for separator in ("\f", "\u2028", "\u2029", "\x85"):
            name = f"ArkLib.Research.«Foo{separator}Bar»"
            with self.subTest(separator=repr(separator)):
                self.assertEqual(
                    list(lean_lexer.import_tokens(f"import {name}\n")),
                    [(1, name)])

    def test_command_word_fragment_does_not_end_import_list(self):
        source = ("import\n"
                  "  ArkLib.Base.«Foo\u2028theorem»\n"
                  "  ArkLib.Research.Secret\n")
        self.assertEqual(
            list(lean_lexer.import_tokens(source)),
            [(2, "ArkLib.Base.«Foo\u2028theorem»"),
             (3, "ArkLib.Research.Secret")])

    def test_crlf_import_lines_still_parse(self):
        source = "import ArkLib.Base\r\nimport ArkLib.Research.Secret\r\n"
        self.assertEqual(
            list(lean_lexer.import_tokens(source)),
            [(1, "ArkLib.Base"), (2, "ArkLib.Research.Secret")])


if __name__ == "__main__":
    unittest.main()
