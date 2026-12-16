"""sorry_census must count a bare `apply?` under an inline alt-carried opener.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When a `first`/`solve` alternative carries a match-family
opener on the same line as its branch — `first | match g with | _ => apply?`,
`first | match g with` with branches on the following lines, or an
alternative line carrying the opener with its branch inline,
`| match g with | _ => apply?` — the bare `apply?` in the branch is in
tactic position and can admit. The walk only accepted a lone opener line or
a plain branch line, so every inline-carried shape read as a term reference
and slipped the census.

Term references stay exempt: an opener after `exact`, a `def` match, and
`exact apply?` elaborate no admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class InlineAltOpenerTest(unittest.TestCase):
    def test_inline_alt_openers_count(self) -> None:
        shapes = {
            "first inline match": (
                "theorem t : True := by\n"
                "  first | match g with | _ => apply?\n"
            ),
            "first inline match branches follow": (
                "theorem t : True := by\n"
                "  first | match g with\n"
                "        | _ => apply?\n"
            ),
            "alternative inline match": (
                "theorem t : True := by\n"
                "  first\n"
                "    | match g with | _ => apply?\n"
            ),
            "first inline cases": (
                "theorem t : True := by\n"
                "  first | cases g with | _ => apply?\n"
            ),
            "first inline induction": (
                "theorem t : True := by\n"
                "  first | induction g with | _ => apply?\n"
            ),
            "first inline fun_induction": (
                "theorem t : True := by\n"
                "  first | fun_induction g with | _ => apply?\n"
            ),
            "solve inline match": (
                "theorem t : True := by\n"
                "  solve | match g with | _ => apply?\n"
            ),
            "alternative inline cases under solve": (
                "theorem t : True := by\n"
                "  solve\n"
                "    | cases g with | _ => apply?\n"
            ),
            "first inline try match": (
                "theorem t : True := by\n"
                "  first | try match g with | _ => apply?\n"
            ),
            "alternative inline try match": (
                "theorem t : True := by\n"
                "  first\n"
                "    | try match g with | _ => apply?\n"
            ),
            "inline branch body next line": (
                "theorem t : True := by\n"
                "  first | match g with | _ =>\n"
                "    apply?\n"
            ),
            "alternative inline branch body next line": (
                "theorem t : True := by\n"
                "  first\n"
                "    | match g with | _ =>\n"
                "      apply?\n"
            ),
            "inline second branch": (
                "theorem t : True := by\n"
                "  first | match g with | _ => trivial | _ => apply?\n"
            ),
            "inline nested match": (
                "theorem t : True := by\n"
                "  first | match g with | _ => match h with | _ => apply?\n"
            ),
            "opener on by line": (
                "theorem t : True := by first | match g with | _ => apply?\n"
            ),
            "opener on by line branches follow": (
                "theorem t : True := by first | match g with\n"
                "        | _ => apply?\n"
            ),
            "inline set_option match": (
                "theorem t : True := by\n"
                "  first | set_option foo true in match g with | _ => apply?\n"
            ),
            "inline branch body follows": (
                "theorem t : True := by\n"
                "  first | match g with\n"
                "        | _ =>\n"
                "          apply?\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "exact first inline": (
                "theorem t : True := by\n"
                "  exact first | match g with | _ => apply?\n"
            ),
            "def first inline": (
                "def f : Nat := first | match g with | _ => apply?\n"
            ),
            "exact match inline": (
                "theorem t : True := by\n"
                "  exact match g with | _ => apply?\n"
            ),
            "exact apply in alternative": (
                "theorem t : True := by\n"
                "  first | exact apply?\n"
            ),
            "exact match in alternative": (
                "theorem t : True := by\n"
                "  first | exact match g with | _ => apply?\n"
            ),
            "let term first inline": (
                "theorem t : True := by\n"
                "  exact (let x := first | match g with | _ => apply?)\n"
            ),
            "exact apply in inline branch": (
                "theorem t : True := by\n"
                "  first | match g with | _ => exact apply?\n"
            ),
            "exact apply": (
                "theorem t : True := by\n"
                "  exact apply?\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == "__main__":
    unittest.main()
