"""sorry_census must count a bare `apply?` under a sequenced alt-carried opener.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When tactic text sequences into a `first`/`solve` whose
alternative carries a match-family opener — `simp; first | match g with |
_ => apply?`, the same with branches on the following lines, or a sequenced
`first` whose alternative line carries the opener,
`simp; first` / `| match g with | _ => apply?` — the bare `apply?` in the
branch is in tactic position and can admit. Neither the sequenced-opener
shape (`simp; match g with`) nor the alt-carried shape (`first | match g
with`) alone describes these lines, so every sequenced alt-carried shape
read as a term reference and slipped the census.

Term references stay exempt: an opener after `exact`, a term match whose
branch sequences, a `let`-term sequence, and `exact apply?` elaborate no
admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class SequencedAltOpenerTest(unittest.TestCase):
    def test_sequenced_alt_openers_count(self) -> None:
        shapes = {
            "sequenced first inline match": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => apply?\n"
            ),
            "sequenced first inline match branches follow": (
                "theorem t : True := by\n"
                "  simp; first | match g with\n"
                "        | _ => apply?\n"
            ),
            "sequenced first inline branch body next line": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ =>\n"
                "    apply?\n"
            ),
            "sequenced first inline branch body follows": (
                "theorem t : True := by\n"
                "  simp; first | match g with\n"
                "    | _ =>\n"
                "      apply?\n"
            ),
            "angle sequenced first inline match": (
                "theorem t : True := by\n"
                "  simp <;> first | match g with | _ => apply?\n"
            ),
            "sequenced solve inline match": (
                "theorem t : True := by\n"
                "  simp; solve | match g with | _ => apply?\n"
            ),
            "sequenced first inline cases": (
                "theorem t : True := by\n"
                "  simp; first | cases g with | _ => apply?\n"
            ),
            "sequenced first inline induction": (
                "theorem t : True := by\n"
                "  simp; first | induction g with | _ => apply?\n"
            ),
            "sequenced first inline fun_induction": (
                "theorem t : True := by\n"
                "  simp; first | fun_induction g with | _ => apply?\n"
            ),
            "sequenced first inline first": (
                "theorem t : True := by\n"
                "  simp; first | first | apply?\n"
            ),
            "sequenced first inline first alternatives follow": (
                "theorem t : True := by\n"
                "  simp; first | first\n"
                "    | apply?\n"
            ),
            "sequenced first inline try match": (
                "theorem t : True := by\n"
                "  simp; first | try match g with | _ => apply?\n"
            ),
            "sequenced try first inline match": (
                "theorem t : True := by\n"
                "  simp; try first | match g with | _ => apply?\n"
            ),
            "sequenced first inline set_option match": (
                "theorem t : True := by\n"
                "  simp; first | set_option foo true in match g with | _ => apply?\n"
            ),
            "sequenced set_option first inline match": (
                "theorem t : True := by\n"
                "  simp; set_option foo true in first | match g with | _ => apply?\n"
            ),
            "twice sequenced first inline match": (
                "theorem t : True := by\n"
                "  simp; ring_nf; first | match g with | _ => apply?\n"
            ),
            "sequenced first alternative inline match": (
                "theorem t : True := by\n"
                "  simp; first\n"
                "    | match g with | _ => apply?\n"
            ),
            "sequenced first alternative match branches follow": (
                "theorem t : True := by\n"
                "  simp; first\n"
                "    | match g with\n"
                "      | _ => apply?\n"
            ),
            "sequenced first on by line alternative inline match": (
                "theorem t : True := by simp; first\n"
                "  | match g with | _ => apply?\n"
            ),
            "sequenced first inline match on by line": (
                "theorem t : True := by simp; first | match g with | _ => apply?\n"
            ),
            "sequenced first inline second branch": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => rfl | _ => apply?\n"
            ),
            "sequenced first inline match second alternative": (
                "theorem t : True := by\n"
                "  simp; first | rfl | match g with | _ => apply?\n"
            ),
            "sequenced first inline nested match": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => match h with | _ => apply?\n"
            ),
            "sequenced first inline nested match branches follow": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => match h with\n"
                "    | _ => apply?\n"
            ),
            "sequenced first inline branch first": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => first | apply?\n"
            ),
            "sequenced first inline branch first alternatives follow": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => first\n"
                "    | apply?\n"
            ),
            "sequenced first inline match parenthesized": (
                "theorem t : True := by\n"
                "  simp; (first | match g with | _ => apply?)\n"
            ),
            "sequenced first inline match bulleted": (
                "theorem t : True := by\n"
                "  · simp; first | match g with | _ => apply?\n"
            ),
            "sequenced first inline match bracket arguments": (
                "theorem t : True := by\n"
                "  simp [foo, bar]; first | match g with | _ => apply?\n"
            ),
            "sequenced first inline match in tactic quotation": (
                "theorem t : True := by\n"
                "  exact `(tactic| simp; first | match g with | _ => apply?)\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "sequenced exact match": (
                "theorem t : True := by\n"
                "  simp; exact match g with | _ => apply?\n"
            ),
            "sequenced first exact match": (
                "theorem t : True := by\n"
                "  simp; first | exact match g with | _ => apply?\n"
            ),
            "exact apply in sequenced inline branch": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => exact apply?\n"
            ),
            "exact match in sequenced inline branch": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => exact match h with | _ => apply?\n"
            ),
            "term match branch sequences": (
                "theorem t : True := by\n"
                "  exact match g with | _ => simp; first | match h with | _ => apply?\n"
            ),
            "let term sequenced first inline": (
                "theorem t : True := by\n"
                "  exact (let x := y; first | match g with | _ => apply?)\n"
            ),
            "sequenced let term match": (
                "theorem t : True := by\n"
                "  simp; exact (let x := y; match g with | _ => apply?)\n"
            ),
            "def sequenced first inline": (
                "def f : Nat := simp; first | match g with | _ => apply?\n"
            ),
            "exact apply sequenced": (
                "theorem t : True := by\n"
                "  simp; exact apply?\n"
            ),
            "refine apply in sequenced inline branch": (
                "theorem t : True := by\n"
                "  simp; first | match g with | _ => refine apply?\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == "__main__":
    unittest.main()
