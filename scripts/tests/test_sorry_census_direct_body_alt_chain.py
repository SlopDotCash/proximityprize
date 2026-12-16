"""sorry_census must count a bare `apply?` under a pending parent whose branch body is itself an alt-carried chain.

`_apply_tactic_position` walks up from an `apply?` to the line that
opens its tactic block. A pending parent whose branch body carries
the next alt-carried level directly, with no sequencing `;` between
levels (`| first | match g with | _ => first | match h with | _ =>
simp;`), was refused by the alt walk: splitting branch bodies on `|`
conflates the nested level's bars with the outer level's, so the
walk met a body that is itself an alt-carried chain and gave up.
The sequenced form of the same parent (`... | _ => simp; first |
match h with | _ => simp;`) already counted.

Term references stay exempt: a nested body opening with
`exact`/`refine` elaborates a term, and a nested `first` whose
alternatives carry no match level stays with the plain-alternative
shapes this walk refuses.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class DirectBodyAltChainTest(unittest.TestCase):
    def test_direct_body_pending_parents_count(self) -> None:
        shapes = {
            'seg separator': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => simp;\n    apply?',
            'seg wrapper': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => try\n    apply?',
            'branchseq separator': 'theorem t : True := by\n  simp; first | match g with | _ => first | match h with | _ => simp;\n    apply?',
            'branchseq wrapper': 'theorem t : True := by\n  simp; first | match g with | _ => first | match h with | _ => try\n    apply?',
            'plain outer separator': 'theorem t : True := by\n  match g with\n  | _ => first | match h with | _ => simp;\n    apply?',
            'plain outer wrapper': 'theorem t : True := by\n  match g with\n  | _ => first | match h with | _ => try\n    apply?',
            'match-seg separator': 'theorem t : True := by\n  match g with\n  | _ => simp; first | match h with | _ => first | match i with | _ => simp;\n    apply?',
            'solve separator': 'theorem t : True := by\n  first\n  | solve | match g with | _ => solve | match h with | _ => simp;\n    apply?',
            'three levels': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => first | match i with | _ => simp;\n    apply?',
            'angle-seq separator': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => simp <;>\n    apply?',
            'sequenced control': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; first | match h with | _ => simp;\n    apply?',
            'single level control': 'theorem t : True := by\n  first\n  | first | match g with | _ => simp;\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_bodies_stay_exempt(self) -> None:
        shapes = {
            'exact paren term': 'theorem t : True := by\n  first\n  | first | match g with | _ => exact (first | match h with | _ => try\n    apply?',
            'refine paren term': 'theorem t : True := by\n  first\n  | first | match g with | _ => refine (first | match h with | _ => simp;\n    apply?',
            'nested exact body': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => exact foo;\n    apply?',
            'plain alternatives only': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp;\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
