"""A UTF-8 BOM before the header must not hide an import.

An editor saving with a BOM prefixes the first line; `import_tokens`
anchored the header at line start, so `\\ufeffimport ArkLib.Research.Foo`
yielded nothing and the research-boundary check passed a production
file importing a research module.
"""
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import lean_lexer  # noqa: E402


class ImportBomTests(unittest.TestCase):
    def test_bom_before_import_is_seen(self):
        live, _ = lean_lexer.live_text("\ufeffimport ArkLib.Research.Foo\n")
        self.assertEqual([(1, "ArkLib.Research.Foo")],
                         list(lean_lexer.import_tokens(live)))

    def test_bom_before_module_header_is_seen(self):
        live, _ = lean_lexer.live_text(
            "\ufeffmodule\npublic import ArkLib.Research.Foo\n")
        self.assertEqual([(2, "ArkLib.Research.Foo")],
                         list(lean_lexer.import_tokens(live)))

    def test_plain_import_unchanged(self):
        self.assertEqual([(1, "ArkLib.Foo")],
                         list(lean_lexer.import_tokens("import ArkLib.Foo\n")))


if __name__ == "__main__":
    unittest.main()
