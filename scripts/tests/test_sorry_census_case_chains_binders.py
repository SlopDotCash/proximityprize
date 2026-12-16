"""sorry_census must count a bare `apply?` behind chained case headers,
case binders carrying their own arrow, and bullet-led case bodies.

Three header shapes put a body in tactic position exactly as a single
plain `case h =>` header does, but were missed:

- Chained headers (`first | case h => case k => apply?`,
  `case h => next => apply?`): the alternative walks stripped one
  header and then refused the body for still carrying a top-level
  `=>`, although the segment, branch-body, and plain-line forms of
  the same chain already counted.
- Binders carrying their own arrow (`case h : (fun x => x) = id =>`,
  `case h : (match n with | _ => True) =>`): the header strip cut at
  the first `=>`, inside the binder, so the remaining text was
  refused; the header arrow is the bracket-depth-0 one.
- A bullet-led case body (`case h => · apply?`, a segment
  `| case h => ·` with the tactic on the next line): the body
  consisted only of leads, which no classification accepted as
  pending.

The same lead blindness hid two bullet shapes: a bullet-led plain
match opener (`· match g with`) never discharged the branch below
it, and a bullet-led bare alternative head as a segment
(`| · first` over `| apply?`) never opened its alternatives.

Term references stay exempt: an `exact`/`refine` or `let` body
behind any of these headers elaborates a term, and a case header
inside a term match stays in term position.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class CaseChainsBindersTest(unittest.TestCase):
    def test_binder_arrows_count(self) -> None:
        shapes = {
            'segment fun binder': 'theorem t : True := by\n  first\n  | case h : (fun x => x) = id => apply?',
            'segment match binder': 'theorem t : True := by\n  first\n  | case h : (match n with | _ => True) => apply?',
            'alternative fun binder': 'theorem t : True := by\n  first | case h : (fun x => x) = id => apply?',
            'alternative match binder': 'theorem t : True := by\n  first | case h : (match n with | _ => True) => apply?',
            'solve segment fun binder': 'theorem t : True := by\n  solve\n  | case h : (fun x => x) = id => apply?',
            'quotation fun binder': 'theorem t : True := by\n  exact `(tactic| first | case h : (fun x => x) = id => apply?)',
            'fun binder alt body': 'theorem t : True := by\n  first\n  | case h : (fun x => x) = id => first | omega | apply?',
            'fun binder match body': 'theorem t : True := by\n  first\n  | case h : (fun x => x) = id => match g with | _ => apply?',
            'fun binder pending body': 'theorem t : True := by\n  first\n  | case h : (fun x => x) = id => simp;\n    apply?',
            'alt branch fun binder': 'theorem t : True := by\n  first | match g with | _ => case h : (fun x => x) = id => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_chained_headers_count(self) -> None:
        shapes = {
            'alternative chain': 'theorem t : True := by\n  first | case h => case k => apply?',
            'case then next': 'theorem t : True := by\n  first | case h => next => apply?',
            'triple chain': 'theorem t : True := by\n  first | case h => case k => case j => apply?',
            'segment chain match body': 'theorem t : True := by\n  first\n  | case h => case k => match g with | _ => apply?',
            'solve chain': 'theorem t : True := by\n  solve | case h => case k => apply?',
            'quotation chain': 'theorem t : True := by\n  exact `(tactic| first | case h => case k => apply?)',
            'segment chain alt head': 'theorem t : True := by\n  first\n  | case h => case k => first\n    | apply?',
            'chain fun binder': 'theorem t : True := by\n  first | case h => case k : (fun x => x) = id => apply?',
            'alt branch chain': 'theorem t : True := by\n  first | match g with | _ => case h => case k => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_bullet_bodies_and_openers_count(self) -> None:
        shapes = {
            'case bullet body': 'theorem t : True := by\n  case h => · apply?',
            'segment case bullet body': 'theorem t : True := by\n  first\n  | case h => · apply?',
            'alternative case bullet body': 'theorem t : True := by\n  first | case h => · apply?',
            'segment case bullet pending': 'theorem t : True := by\n  first\n  | case h => ·\n    apply?',
            'bullet match branch case': 'theorem t : True := by\n  · match g with\n  | _ => case h => apply?',
            'bullet match branch': 'theorem t : True := by\n  · match g with\n  | _ => apply?',
            'segment bullet alt head': 'theorem t : True := by\n  first\n  | · first\n    | apply?',
            'segment bullet alt case segment': 'theorem t : True := by\n  first\n  | · first\n    | case h => apply?',
            'segment wrapper alt head': 'theorem t : True := by\n  first\n  | try first\n    | apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_bodies_stay_exempt(self) -> None:
        shapes = {
            'chain exact': 'theorem t : True := by\n  first | case h => case k => exact apply?',
            'segment chain let': 'theorem t : True := by\n  first\n  | case h => case k => let x := 1; apply?',
            'fun binder exact': 'theorem t : True := by\n  first | case h : (fun x => x) = id => exact apply?',
            'fun binder term match': 'theorem t : True := by\n  first\n  | case h : (fun x => x) = id => exact match g with | _ => apply?',
            'case bullet exact': 'theorem t : True := by\n  case h => · exact apply?',
            'segment case bullet exact': 'theorem t : True := by\n  first\n  | case h => · exact apply?',
            'case bullet pending exact': 'theorem t : True := by\n  case h => ·\n  exact apply?',
            'bullet branch exact': 'theorem t : True := by\n  · match g with\n  | _ => exact apply?',
            'bullet branch case exact': 'theorem t : True := by\n  · match g with\n  | _ => case h => exact apply?',
            'segment bullet alt exact': 'theorem t : True := by\n  first\n  | · first\n    | exact apply?',
            'term case fun binder': 'theorem t : True := by\n  exact match g with | _ => case h : (fun x => x) = id => apply?',
            'quotation chain exact': 'theorem t : True := by\n  exact `(tactic| first | case h => case k => exact apply?)',
            'chain term alt': 'theorem t : True := by\n  exact first | case h => case k => apply?',
            'segment chain refine': 'theorem t : True := by\n  first\n  | case h => case k => refine apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
