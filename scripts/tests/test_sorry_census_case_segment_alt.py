"""sorry_census must count a bare `apply?` behind a `case`/`next` alternative.

A `case`/`next` header as an alternative (`first | case h => apply?`)
or as an alternative segment (`first`, then `| case h => apply?`)
puts its body in tactic position exactly as a plain alternative or a
segment match branch does. The walks refused every such shape: the
alternative walks reject any alternative carrying a top-level `=>`,
and the segment walk never discharged a case-headed segment against
the enclosing alternative head. A case body that is itself an
alternative chain, a match opener, a pending sequence, or a nested
alternative head carries its alternatives and branches the same way,
and a segment that is a bare alternative head (`| first` over
`| apply?`) opens its alternatives on the following lines.

Term references stay exempt: an `exact`/`refine` case body elaborates
a term, a `let` case body is a term shape, and a case header inside a
term match stays in term position.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class CaseSegmentAltTest(unittest.TestCase):
    def test_case_alternatives_count(self) -> None:
        shapes = {
            'case same line': 'theorem t : True := by\n  first | case h => apply?',
            'next same line': 'theorem t : True := by\n  first | next => apply?',
            'case segment': 'theorem t : True := by\n  first\n  | case h => apply?',
            'next segment': 'theorem t : True := by\n  first\n  | next => apply?',
            'case prime segment': "theorem t : True := by\n  first\n  | case' h => apply?",
            'case second alternative': 'theorem t : True := by\n  first\n  | omega\n  | case h => apply?',
            'case in solve': 'theorem t : True := by\n  solve\n  | case h => apply?',
            'case bullet segment': 'theorem t : True := by\n  · first\n  | case h => apply?',
            'case in match segment': 'theorem t : True := by\n  match g with\n  | _ => first\n    | case h => apply?',
            'case in fun_induction': 'theorem t : True := by\n  fun_induction f with\n  | case1 => first\n    | case h => apply?',
            'case in quotation': 'theorem t : True := by\n  exact `(tactic| first\n  | case h => apply?)',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_case_bodies_count(self) -> None:
        shapes = {
            'case alt body': 'theorem t : True := by\n  first\n  | case h => first | omega | apply?',
            'case match body': 'theorem t : True := by\n  first\n  | case h => match g with | _ => apply?',
            'case match opener': 'theorem t : True := by\n  first\n  | case h => match g with\n    | _ => apply?',
            'case sequenced body': 'theorem t : True := by\n  first\n  | case h => simp; apply?',
            'case alt-carried body': 'theorem t : True := by\n  first\n  | case h => first | match g with | _ => apply?',
            'case alt-carried branches': 'theorem t : True := by\n  first\n  | case h => first | match g with\n    | _ => apply?',
            'case before match alternative': 'theorem t : True := by\n  first | case h => simp | match g with | _ => apply?',
            'case match alternative': 'theorem t : True := by\n  first | case h => match g with | _ => apply?',
            'case branch pending': 'theorem t : True := by\n  first\n  | case h => match g with | _ => simp;\n    apply?',
            'case nested alt': 'theorem t : True := by\n  first\n  | case h => first\n    | omega\n    | apply?',
            'case deep': 'theorem t : True := by\n  first\n  | omega\n  | case h => first\n    | match g with\n    | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_case_pending_bodies_count(self) -> None:
        shapes = {
            'case body follows': 'theorem t : True := by\n  first\n  | case h =>\n    apply?',
            'case separator pending': 'theorem t : True := by\n  first\n  | case h => simp;\n    apply?',
            'case wrapper pending': 'theorem t : True := by\n  first\n  | case h => try\n    apply?',
            'next separator pending': 'theorem t : True := by\n  first\n  | next => simp;\n    apply?',
            'branch body case pending': 'theorem t : True := by\n  match g with\n  | _ => case h => simp;\n    apply?',
            'alt branch body case': 'theorem t : True := by\n  first | match g with | _ => case h => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_nested_segment_heads_count(self) -> None:
        shapes = {
            'segment head': 'theorem t : True := by\n  first\n  | first\n    | omega\n    | apply?',
            'segment head three levels': 'theorem t : True := by\n  first\n  | first\n    | first\n      | apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_case_bodies_stay_exempt(self) -> None:
        shapes = {
            'case exact': 'theorem t : True := by\n  first\n  | case h => exact apply?',
            'case exact match': 'theorem t : True := by\n  first\n  | case h => exact match g with | _ => apply?',
            'case refine': 'theorem t : True := by\n  first\n  | case h => refine apply?',
            'case let': 'theorem t : True := by\n  first\n  | case h => let x := 1; apply?',
            'case exact same line': 'theorem t : True := by\n  first | case h => exact apply?',
            'case in term match': 'theorem t : True := by\n  exact match g with | _ => case h => apply?',
            'term nested head': 'theorem t : True := by\n  exact match g with\n  | _ => first\n    | omega\n    | apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
