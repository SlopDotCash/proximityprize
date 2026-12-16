"""sorry_census must count a bare `apply?` under a pending parent whose final level opens with a lone `(`/`{`.

`_apply_tactic_position` walks up from an `apply?` to the line that
opens its tactic block. A separator-pending or wrapper-pending
parent whose final level is parenthesized or braced (`simp; first |
match g with | _ => simp; (first | match h with | _ => try`) leaves
its opener unmatched before the `apply?` line, so the top-level
sequence split refused the parent and the walk missed the `apply?`.
The balanced form of the same parent already counted.

Term references stay exempt: a parenthesis opening an
`exact`/`refine` term, and a parenthesized remainder that is not a
branch level, elaborate no admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class ParenFinalPendingTest(unittest.TestCase):
    def test_paren_final_pending_parents_count(self) -> None:
        shapes = {
            'seg wrapper paren': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; (first | match h with | _ => try\n    apply?',
            'seg separator paren': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; (first | match h with | _ => simp;\n    apply?',
            'match-seg wrapper paren': 'theorem t : True := by\n  match g with\n  | _ => simp; (first | match h with | _ => try\n    apply?',
            'seg wrapper brace': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; { first | match h with | _ => try\n    apply?',
            'seg plain-match final paren': 'theorem t : True := by\n  first\n  | simp; match g with | _ => simp; (match h with | _ => try\n    apply?',
            'branchseq wrapper paren': 'theorem t : True := by\n  simp; first | match g with | _ => simp; (first | match h with | _ => try\n    apply?',
            'branchseq separator paren': 'theorem t : True := by\n  simp; first | match g with | _ => simp; (first | match h with | _ => simp;\n    apply?',
            'seg wrapper angle-seq paren': 'theorem t : True := by\n  first\n  | simp <;> first | match g with | _ => simp <;> (first | match h with | _ => try\n    apply?',
            'seg wrapper plain control': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; first | match h with | _ => try\n    apply?',
            'balanced paren control': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; (first | match h with | _ => simp);\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_parens_stay_exempt(self) -> None:
        shapes = {
            'exact paren term': 'theorem t : True := by\n  match g with\n  | _ => exact (first | match h with | _ => try\n    apply?',
            'refine paren term': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => refine (first | match h with | _ => try\n    apply?',
            'paren non-branch remainder': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; (simp;\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
