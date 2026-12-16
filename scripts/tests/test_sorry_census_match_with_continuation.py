"""sorry_census must count a bare `apply?` under a `match ... with` split across lines.

`_TACTIC_MATCH_RE` requires `with` on the opener's own line. Lean allows
the scrutinee and the `with` to continue on later lines (`match h` then
`with`, or `match f` then `x with`), and a bare `apply?` in a branch of
that match is in tactic position and can admit. The parent walk never
recognized the opener, so every split shape read as a term reference and
slipped the census.

Term-mode matches stay exempt: `exact match h` continued the same way,
and a `def` match, elaborate no admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text):
    return sorry_census.library_search_admit_tokens(
        text, sorry_census.strip_comments_map(text))


class MatchWithContinuationTest(unittest.TestCase):
    def test_split_with_counts(self):
        for text in (
            "theorem t : True := by match h\n  with\n| _ => apply?\n",
            "theorem t : True := by\n  match true\n    with\n  | true => apply?\n",
            "theorem t : True := by\n  match true\n    with\n  | true =>\n    apply?\n",
            "theorem t : True := by induction h\n  with\n| zero => apply?\n",
            "theorem t : True := by cases h\n  with\n| _ => apply?\n",
            "theorem t : True := by\n  fun_induction f\n    with\n  | case1 => apply?\n",
        ):
            with self.subTest(text=text):
                self.assertEqual([token for _, token in hits(text)], ["apply?"])

    def test_split_scrutinee_counts(self):
        for text in (
            "theorem t : True := by match f\n    x with\n| _ => apply?\n",
            "theorem t : True := by\n  match f\n      x with\n  | _ => apply?\n",
            "theorem t : True := by match\n  h with\n| _ => apply?\n",
            "theorem t : True := by\n  induction n\n    with\n  | zero => trivial\n  | succ n ih => apply?\n",
        ):
            with self.subTest(text=text):
                self.assertEqual([token for _, token in hits(text)], ["apply?"])

    def test_term_matches_stay_exempt(self):
        for text in (
            "theorem t : True := by exact match h\n  with\n| _ => apply?\n",
            "theorem t : True := by\n  exact match h\n    with\n  | _ => apply?\n",
            "def x : Nat := match h\n  with\n| _ => apply?\n",
            "theorem t : True := by exact apply?\n",
        ):
            with self.subTest(text=text):
                self.assertEqual(hits(text), [])


if __name__ == "__main__":
    unittest.main()
