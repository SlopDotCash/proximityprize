#!/usr/bin/env python3
"""A quoted alias direction containing a comma is one declaration.

`alias ⟨«a,b», bar⟩` was split at the quoted comma (and the angle group
was closed at the quote's `»`), cataloguing a fabricated `Foo.b` and
dropping both real declarations.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
sys.path.insert(0, str(SCRIPTS_DIR))
import extract_declarations


class AliasQuotedCommaTests(unittest.TestCase):
    def test_quoted_comma_direction(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Alias.lean"
            path.write_text(
                "namespace Foo\n"
                "alias \u27e8\u00aba,b\u00bb, bar\u27e9 := foo_bar_iff\n",
                encoding="utf-8",
            )
            records = extract_declarations.parse_file(path)
        names = [r["name"] for r in records if r.get("kind") == "alias"]
        self.assertEqual(names, ["Foo.\u00aba,b\u00bb", "Foo.bar"])


if __name__ == "__main__":
    unittest.main()
