"""sorry_census must count a bare `apply?` under a sequenced match branch alternative.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When tactic text sequences into a match-family opener
whose branch body opens a `first`/`solve` alternative —
`simp; match g with | _ => first | apply?`, the same with the alternative
lines or the branch body on the following lines — the bare `apply?` in
that alternative is in tactic position and can admit. Neither the
sequenced-opener shape (`simp; match g with | _ => apply?`) nor the
branch-carried shape alone describes these lines, so every sequenced
match branch alternative read as a term reference and slipped the census.

Term references stay exempt: an opener after `exact`, a branch body
opening with `exact`/`refine`, a term match whose branch sequences, a
`let`-term sequence, and `exact apply?` elaborate no admission and must
not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class SequencedMatchBranchAltTest(unittest.TestCase):
    def test_sequenced_match_branch_alternatives_count(self) -> None:
        shapes = {
            "sequenced match branch first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | apply?\n"
            ),
            "angle sequenced match branch first": (
                "theorem t : True := by\n"
                "  simp <;> match g with | _ => first | apply?\n"
            ),
            "sequenced match branch solve": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => solve | apply?\n"
            ),
            "sequenced cases branch first": (
                "theorem t : True := by\n"
                "  simp; cases g with | _ => first | apply?\n"
            ),
            "sequenced induction branch first": (
                "theorem t : True := by\n"
                "  simp; induction g with | _ => first | apply?\n"
            ),
            "sequenced fun_induction branch first": (
                "theorem t : True := by\n"
                "  simp; fun_induction g with | _ => first | apply?\n"
            ),
            "sequenced match second branch first": (
                "theorem t : True := by\n"
                "  simp; match g with | a => simp | _ => first | apply?\n"
            ),
            "sequenced match branch try first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => try first | apply?\n"
            ),
            "sequenced match branch second alternative": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | simp | apply?\n"
            ),
            "sequenced match branch nested first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | first | apply?\n"
            ),
            "sequenced match branch alt match alt": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | match h with | _ => first | apply?\n"
            ),
            "sequenced match branch alt nested match branches": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | match h with | _ => simp | _ => apply?\n"
            ),
            "sequenced match branch set_option first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => set_option foo true in first | apply?\n"
            ),
            "set_option sequenced match branch first": (
                "theorem t : True := by\n"
                "  set_option foo true in simp; match g with | _ => first | apply?\n"
            ),
            "double sequenced match branch first": (
                "theorem t : True := by\n"
                "  simp; ring_nf; match g with | _ => first | apply?\n"
            ),
            "sequenced match branch first tactic quotation": (
                "theorem t : True := by\n"
                "  exact `(tactic| simp; match g with | _ => first | apply?)\n"
            ),
            "sequenced match branch first bracket arguments": (
                "theorem t : True := by\n"
                "  simp [foo, bar]; match g with | _ => first | apply?\n"
            ),
            "sequenced match scrutinee brackets branch first": (
                "theorem t : True := by\n"
                "  simp; match g [x] with | _ => first | apply?\n"
            ),
            "sequenced match pattern arguments branch first": (
                "theorem t : True := by\n"
                "  simp; match g with | .some x => first | apply?\n"
            ),
            "sequenced match branch first parenthesized": (
                "theorem t : True := by\n"
                "  (simp; match g with | _ => first | apply?)\n"
            ),
            "sequenced match branch first bulleted": (
                "theorem t : True := by\n"
                "  · simp; match g with | _ => first | apply?\n"
            ),
            "sequenced match branch first show_term": (
                "theorem t : True := by\n"
                "  show_term simp; match g with | _ => first | apply?\n"
            ),
            "sequenced match branch first all_goals": (
                "theorem t : True := by\n"
                "  all_goals simp; match g with | _ => first | apply?\n"
            ),
            "sequenced match branch first repeat": (
                "theorem t : True := by\n"
                "  repeat simp; match g with | _ => first | apply?\n"
            ),
            "sequenced match branch alternatives follow": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first\n"
                "  | apply?\n"
            ),
            "sequenced match branch second alternative follows": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first\n"
                "  | simp\n"
                "  | apply?\n"
            ),
            "by line sequenced match branch alternatives follow": (
                "theorem t : True := by simp; match g with | _ => first\n"
                "  | apply?\n"
            ),
            "sequenced match branch alternative indented": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first\n"
                "    | apply?\n"
            ),
            "sequenced match branch alternative lines follow": (
                "theorem t : True := by\n"
                "  simp; match g with\n"
                "  | _ => first\n"
                "  | apply?\n"
            ),
            "sequenced match branch body next line": (
                "theorem t : True := by\n"
                "  simp; match g with | _ =>\n"
                "    first | apply?\n"
            ),
            "sequenced match branch body alt match next line": (
                "theorem t : True := by\n"
                "  simp; match g with | _ =>\n"
                "    first | match h with | _ => apply?\n"
            ),
            "sequenced match branch body nested first next line": (
                "theorem t : True := by\n"
                "  simp; match g with | _ =>\n"
                "    first | first | apply?\n"
            ),
            "sequenced match branch alternative after parenthesized term match": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | exact (match h with | _ => 1) | apply?\n"
            ),
            "sequenced match branch alternative after nested parenthesized term match": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | exact (match h with | _ => 1 | _ => 2) | apply?\n"
            ),
            "sequenced match multi-pattern branch first": (
                "theorem t : True := by\n"
                "  simp; match g with | .some x | .none => first | apply?\n"
            ),
            "sequenced match multi-pattern branch alternatives follow": (
                "theorem t : True := by\n"
                "  simp; match g with | .some x | .none => first\n"
                "  | apply?\n"
            ),
            "sequenced match branch parenthesized alternative": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => first | (first | apply?)\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "exact match branch first": (
                "theorem t : True := by\n"
                "  exact match g with | _ => first | apply?\n"
            ),
            "exact term match branch sequences": (
                "theorem t : True := by\n"
                "  exact match g with | _ => simp; match h with | _ => first | apply?\n"
            ),
            "sequenced match branch exact first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => exact first | apply?\n"
            ),
            "sequenced match branch refine first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => refine first | apply?\n"
            ),
            "sequenced match branch exact parenthesized first": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => exact (first | apply?)\n"
            ),
            "exact parenthesized sequenced match": (
                "theorem t : True := by\n"
                "  exact (simp; match g with | _ => first | apply?)\n"
            ),
            "exact apply term": (
                "theorem t : True := by\n"
                "  exact apply?\n"
            ),
            "let term sequence": (
                "theorem t : True := by\n"
                "  exact (let x := 1; apply?)\n"
            ),
            "sequenced match multi-pattern branch plain body": (
                "theorem t : True := by\n"
                "  simp; match g with | .some x | .none => simp | apply?\n"
            ),
            "sequenced match branch exact parenthesized bar term": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => exact (a | apply?)\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text), [])

    def test_string_bar_stays_masked(self) -> None:
        # A `|` inside a string literal is masked out before position
        # checks, so it cannot open an alternative for the `apply?`
        # spelling inside the same string.
        text = (
            "theorem t : True := by\n"
            "  simp; match g with | _ => first | simp [foo \"a | apply?\"]\n"
        )
        mask = sorry_census.strip_comments_map(text)
        found = [tactic for _, tactic in
                 sorry_census.library_search_admit_tokens(text, mask)]
        self.assertEqual(found, [])


if __name__ == "__main__":
    unittest.main()
