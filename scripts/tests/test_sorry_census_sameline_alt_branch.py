"""sorry_census must count a bare `apply?` in a same-line alt-carried branch.

An alternative chain whose match-family alternative carries the
`apply?` in its branch on the same line (`first | match h with |
_ => apply?`) puts it in tactic position exactly as the sequenced
form (`simp; first | match h with | _ => apply?`) does. The walk
refused it: the alt-branch prefix gate required the walk to cross a
parent line the older walks refuse, but on a plain tactic line (or
behind `by`, a bullet, or a wrapper lead such as `try`/`all_goals`)
no parent line intervenes between the chain and the tactic start
that opened the block. A segment carrying a plain match-family
branch (`| match h with | _ => apply?`, `| cases h with | inl x
=> apply?`) likewise owes the enclosing alternative head, which
the walk never discharged, and a branch body sequencing into a
plain alternative chain (`| _ => omega; first | rfl | apply?`)
fills that chain's last alternative with the `apply?`. Finally, a
plain alternative segment after match branches whose separator or
wrapper is pending (`| simp;`, `| try`, at the alternative indent
below the branches) sequences into the following line and owes the
alternative head the same way.

Term references stay exempt: an `exact`/`refine` alternative or
branch body elaborates a term, an `exact`-led parenthesized chain
is not an alt-branch level, and a `let` alternative is a term
shape.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class SameLineAltBranchTest(unittest.TestCase):
    def test_plain_line_alt_branches_count(self) -> None:
        shapes = {
            'match branch': 'theorem t : True := by\n  first | match h with | _ => apply?',
            'cases branch': 'theorem t : True := by\n  first | cases h with | inl x => apply? | inr x => simp',
            'induction branch': 'theorem t : True := by\n  first | induction h with | zero => apply? | succ n ih => simp',
            'match multi branch': 'theorem t : True := by\n  first | match h with | .some x => apply? | .none => simp',
            'match second branch': 'theorem t : True := by\n  first | match h with | .some x => omega | .none => apply?',
            'solve branch': 'theorem t : True := by\n  solve | match h with | _ => apply?',
            'by same line': 'theorem t : True := by first | match h with | _ => apply?',
            'exact by block': 'theorem t : True := by\n  exact (by first | match h with | _ => apply?)',
            'paren tactic': 'theorem t : True := by\n  (first | match h with | _ => apply?)',
            'nested three levels': 'theorem t : True := by\n  first | match g with | _ => first | match h with | _ => first | match i with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_wrapper_led_alt_branches_count(self) -> None:
        shapes = {
            'try': 'theorem t : True := by\n  try first | match h with | _ => apply?',
            'bullet': 'theorem t : True := by\n  · first | match h with | _ => apply?',
            'all goals': 'theorem t : True := by\n  all_goals first | match h with | _ => apply?',
            'repeat': 'theorem t : True := by\n  repeat first | match h with | _ => apply?',
            'focus': 'theorem t : True := by\n  focus first | match h with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_segment_alt_branches_count(self) -> None:
        shapes = {
            'match segment': 'theorem t : True := by\n  first\n  | match h with | _ => apply?',
            'cases segment': 'theorem t : True := by\n  first\n  | cases h with | inl x => apply? | inr x => simp',
            'induction segment': 'theorem t : True := by\n  first\n  | induction h with | zero => apply? | succ n ih => simp',
            'induction second branch': 'theorem t : True := by\n  first\n  | induction h with | zero => omega | succ n ih => apply?',
            'segment branch alt': 'theorem t : True := by\n  first\n  | match h with | _ => first | omega | apply?',
            'segment branch alt match': 'theorem t : True := by\n  first\n  | match h with | _ => first | match i with | _ => apply?',
            'solve segment': 'theorem t : True := by\n  solve\n  | match h with | _ => apply?',
            'try segment': 'theorem t : True := by\n  try first\n  | match h with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_sequenced_branch_alt_counts(self) -> None:
        shapes = {
            'branch sequenced alt': 'theorem t : True := by\n  match g with\n  | _ => omega; first | rfl | apply?',
            'segment sequenced alt': 'theorem t : True := by\n  first\n  | match h with | _ => omega; first | rfl | apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_post_match_segment_pending_counts(self) -> None:
        shapes = {
            'separator pending': 'theorem t : True := by\n  first\n  | match h with\n    | _ => omega\n  | simp;\n    apply?',
            'wrapper pending': 'theorem t : True := by\n  first\n  | match h with\n    | _ => omega\n  | try\n    apply?',
            'angle pending': 'theorem t : True := by\n  first\n  | match h with\n    | _ => omega\n  | simp <;>\n    apply?',
            'sequenced pending': 'theorem t : True := by\n  first\n  | match h with\n    | _ => omega\n  | simp; omega;\n    apply?',
            'wrapper after separator': 'theorem t : True := by\n  first\n  | match h with\n    | _ => omega\n  | simp; try\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_shapes_stay_exempt(self) -> None:
        shapes = {
            'exact branch': 'theorem t : True := by\n  first | match h with | _ => exact apply?',
            'exact alternative': 'theorem t : True := by\n  first | exact apply? | simp',
            'refine alternative': 'theorem t : True := by\n  first | refine apply? | simp',
            'let alternative': 'theorem t : True := by\n  first | let x := apply? | simp',
            'exact paren chain': 'theorem t : True := by\n  exact (first | match h with | _ => apply?)',
            'branch exact alt': 'theorem t : True := by\n  match g with\n  | _ => first | exact apply?',
            'post match exact pending': 'theorem t : True := by\n  first\n  | match h with\n    | _ => omega\n  | exact foo;\n    apply?',
            'term reference': 'theorem t : True := by\n  exact apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
