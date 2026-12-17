"""Angle-bracket `alias` directions must enter the KB declaration catalog.

`alias ⟨foo, bar⟩ := foo_bar_iff` creates both `foo` and `bar`, and
`alias ⟨_, funext_heq⟩ := funext_heq_iff` (ArkLib/Data/Fin/Basic.lean)
creates `funext_heq`. The declaration regex's name group cannot match
the `⟨`, so `scripts/kb/extract_declarations.py` catalogued each such
command as one anonymous alias (`_anon_alias_<line>`) and neither
created declaration appeared in the catalog.
"""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
KB_DIR = SCRIPTS_DIR / "kb"
sys.path.insert(0, str(KB_DIR))

import extract_declarations as ed


def parse_source(text: str) -> list[dict]:
    """Parse `text` as one Lean file and return its declaration records."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Sample.lean"
        path.write_text(text, encoding="utf-8")
        return ed.parse_file(path)


class AliasAngleTests(unittest.TestCase):
    def test_both_directions_are_catalogued(self):
        decls = parse_source(
            "namespace Foo\n"
            "theorem foo_bar_iff : True ↔ True := Iff.rfl\n"
            "alias ⟨foo_of_bar, bar_of_foo⟩ := foo_bar_iff\n"
            "end Foo\n"
        )
        self.assertEqual(
            [(d["kind"], d["name"], d["short_name"], d["line"]) for d in decls],
            [
                ("theorem", "Foo.foo_bar_iff", "foo_bar_iff", 2),
                ("alias", "Foo.foo_of_bar", "foo_of_bar", 3),
                ("alias", "Foo.bar_of_foo", "bar_of_foo", 3),
            ],
        )

    def test_blank_direction_creates_no_record(self):
        decls = parse_source(
            "alias ⟨_, funext_heq⟩ := funext_heq_iff\n"
        )
        self.assertEqual(
            [(d["kind"], d["name"], d["namespace"]) for d in decls],
            [("alias", "funext_heq", "")],
        )

    def test_all_blank_directions_stay_anonymous(self):
        decls = parse_source(
            "alias ⟨_, _⟩ := foo_bar_iff\n"
        )
        self.assertEqual([d["name"] for d in decls], ["_anon_alias_1"])

    def test_plain_alias_still_catalogued_once(self):
        decls = parse_source(
            "alias foo := bar\n"
        )
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls],
            [("alias", "foo")],
        )


if __name__ == "__main__":
    unittest.main()
