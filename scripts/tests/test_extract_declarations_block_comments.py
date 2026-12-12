"""Block-comment prose must not enter the KB declaration catalog.

`scripts/kb/extract_declarations.py` used to track only `/--` docstrings,
so any line inside a `/- ... -/` block comment that started with a
declaration keyword was recorded as a declaration — including whole parked
files wrapped in one outer block comment (`ArkLib/Interaction/Oracle/
Core.lean`, `Spec.lean`) and prose lines inside `/-!` module docstrings
(e.g. `ArkLib/Commitments/Functional/Hachi/Correctness.lean:26`).
`namespace`/`section`/`end` lines inside such blocks could move the
namespace stack the same way.
"""

import sys
import tempfile
import unittest
from pathlib import Path

KB_DIR = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB_DIR))

import extract_declarations as ed


def parse_source(text: str) -> list[dict]:
    """Parse `text` as one Lean file and return its declaration records."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Sample.lean"
        path.write_text(text, encoding="utf-8")
        return ed.parse_file(path)


class BlockCommentTests(unittest.TestCase):
    def test_decl_keyword_in_module_docstring_ignored(self):
        decls = parse_source(
            "/-!\n"
            "# Notes\n"
            "\n"
            "lemma `endPieceCheck_eq_true_iff`. This is a genuine terminal\n"
            "verifier — it can reject — so the proof must handle it.\n"
            "-/\n"
            "theorem real_one : True := trivial\n"
        )
        self.assertEqual([d["short_name"] for d in decls], ["real_one"])

    def test_decl_keyword_in_plain_block_comment_ignored(self):
        decls = parse_source(
            "theorem before : True := trivial\n"
            "/-\n"
            "theorem phantom_one (x : Nat) : Nat := x\n"
            "def phantom_two : Nat := 0\n"
            "-/\n"
            "theorem after : True := trivial\n"
        )
        self.assertEqual(
            [d["short_name"] for d in decls], ["before", "after"]
        )

    def test_prose_line_closing_a_block_comment_ignored(self):
        decls = parse_source(
            "/-!\n"
            "theorem instantiates with this genuine binary decomposition. -/\n"
            "theorem real_one : True := trivial\n"
        )
        self.assertEqual([d["short_name"] for d in decls], ["real_one"])

    def test_whole_parked_file_wrapped_in_block_comment_has_no_decls(self):
        decls = parse_source(
            "/-! # PARKED MODULE\n"
            "\n"
            "Parked to keep the root build green. -/\n"
            "\n"
            "/-\n"
            "/-\n"
            "Copyright (c) 2026 ArkLib Contributors. All rights reserved.\n"
            " -/\n"
            "import ArkLib.Interaction.Reduction\n"
            "\n"
            "/- !\n"
            "# Oracle Decoration\n"
            " -/\n"
            "\n"
            "namespace Interaction\n"
            "\n"
            "abbrev OracleDecoration (spec : Spec) := spec\n"
            "\n"
            "theorem decoration_ok : True := trivial\n"
            "\n"
            "end Interaction\n"
            "\n"
            "-/\n"
        )
        self.assertEqual(decls, [])

    def test_namespace_and_end_in_block_comment_do_not_move_stack(self):
        decls = parse_source(
            "namespace Foo\n"
            "/-\n"
            "namespace Bar\n"
            "theorem phantom_in_bar : True := trivial\n"
            "end Bar\n"
            "-/\n"
            "theorem still_foo : True := trivial\n"
            "/- end Foo -/\n"
            "theorem also_foo : True := trivial\n"
            "end Foo\n"
        )
        self.assertEqual(
            [(d["short_name"], d["name"]) for d in decls],
            [("still_foo", "Foo.still_foo"), ("also_foo", "Foo.also_foo")],
        )

    def test_nested_block_comment_prose_ignored(self):
        decls = parse_source(
            "/- outer\n"
            "theorem phantom_outer : True := trivial\n"
            "/- inner theorem phantom_inner : True := trivial -/\n"
            "theorem phantom_after_inner : True := trivial\n"
            "-/\n"
            "theorem real_one : True := trivial\n"
        )
        self.assertEqual([d["short_name"] for d in decls], ["real_one"])

    def test_string_containing_block_comment_openers_is_code(self):
        decls = parse_source(
            'def marker : String := "/- not a comment"\n'
            "theorem after_string : True := trivial\n"
        )
        self.assertEqual(
            [d["short_name"] for d in decls], ["marker", "after_string"]
        )

    def test_line_comment_containing_block_comment_opener_is_code(self):
        decls = parse_source(
            "-- /- not a comment\n"
            "theorem real_one : True := trivial\n"
        )
        self.assertEqual([d["short_name"] for d in decls], ["real_one"])

    def test_docstring_still_attaches_to_declaration(self):
        decls = parse_source(
            "/-- A real docstring. -/\n"
            "theorem documented : True := trivial\n"
            "/--\n"
            "A multi-line docstring.\n"
            "-/\n"
            "theorem also_documented : True := trivial\n"
        )
        self.assertEqual(
            [(d["short_name"], d["doc"]) for d in decls],
            [
                ("documented", "A real docstring."),
                ("also_documented", "A multi-line docstring."),
            ],
        )

    def test_block_comment_between_docstring_and_decl_keeps_doc(self):
        decls = parse_source(
            "/-- A real docstring. -/\n"
            "/- an intervening note -/\n"
            "theorem documented : True := trivial\n"
        )
        self.assertEqual(
            [(d["short_name"], d["doc"]) for d in decls],
            [("documented", "A real docstring.")],
        )


if __name__ == "__main__":
    unittest.main()
