"""A docstring survives a modifier wrapped onto its own line.

Attributes already may sit between a docstring and its declaration,
but a modifier-only line (`private`, `public`, `noncomputable`, ...)
was treated as intervening content and dropped the pending doc, so
the catalog recorded the declaration with no docstring.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


def decls(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Fixture.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["short_name"], d["kind"], d["doc"]) for d in parse_file(path)]


class DocstringModifierLineTests(unittest.TestCase):
    def test_modifier_on_own_line_keeps_doc(self):
        for modifier in ("private", "public", "protected", "noncomputable",
                         "private noncomputable", "@[simp] private"):
            with self.subTest(modifier=modifier):
                self.assertEqual(
                    decls(f"/-- doc -/\n{modifier}\ntheorem foo : True := trivial\n"),
                    [("foo", "theorem", "doc")])

    def test_intervening_command_still_drops_doc(self):
        self.assertEqual(
            decls("/-- doc -/\ndef bar := 2\ntheorem foo : True := trivial\n"),
            [("bar", "def", "doc"), ("foo", "theorem", "")])


if __name__ == "__main__":
    unittest.main()
