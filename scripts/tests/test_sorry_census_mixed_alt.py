"""sorry_census must count a bare `apply?` under an alternative chain whose match alternative is not first.

`_apply_tactic_position` walks up from an `apply?` to the line that
opens its tactic block. An alternative chain mixing plain tactic
alternatives before a match alternative (`first | simp | match h
with | _ => omega;`) sequences onward exactly as the match-first
form does, so an `apply?` continuing it after the pending separator,
under its trailing wrapper, in a paren/brace final level, or filling
its branch on the same line is in tactic position and can admit.
The walk refused it: the alt-carried walk required the match
alternative to come first, and the match-free walk refused any match
alternative, so a mixed chain fell between them. A sequenced
alternative (`first | simp; omega | match h with | _ =>`) was cut
across by the sequence split the same way, and a branch-sequenced
chain whose first level sits in the first sequenced part (`first |
match g with | _ => omega; first | match h with | _ =>`) was
refused for want of a third part.

Term references stay exempt: an `exact`/`refine` alternative or
branch body elaborates a term, a `let` alternative is a term shape,
and a plain pending parent with no branch structure (`| _ => simp;`)
stays with the continuation shapes this walk refuses.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class MixedAltTest(unittest.TestCase):
    def test_mixed_pending_parents_count(self) -> None:
        shapes = {
            'seg separator': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => omega;\n    apply?',
            'seg angle-seq': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => omega <;>\n    apply?',
            'seg wrapper': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => omega; try\n    apply?',
            'plain outer separator': 'theorem t : True := by\n  match g with\n  | _ => first | simp | match h with | _ => omega;\n    apply?',
            'sequenced separator': 'theorem t : True := by\n  simp; first | omega | match h with | _ => simp;\n    apply?',
            'two plain first': 'theorem t : True := by\n  first\n  | first | simp | omega | match h with | _ => simp;\n    apply?',
            'multi branch': 'theorem t : True := by\n  first\n  | first | simp | match h with | .some x => omega | .none => simp;\n    apply?',
            'multi pattern': 'theorem t : True := by\n  first\n  | first | simp | match h with | .some x | .none => omega;\n    apply?',
            'branch then alt': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => first | omega;\n    apply?',
            'nested mixed': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => first | omega | match i with | _ => simp;\n    apply?',
            'paren final': 'theorem t : True := by\n  simp; first | match g with | _ => simp; (first | omega | match h with | _ => simp;\n    apply?',
            'brace final': 'theorem t : True := by\n  simp; first | match g with | _ => simp; {first | omega | match h with | _ => simp;\n    apply?',
            'cases alternative': 'theorem t : True := by\n  first\n  | first | simp | cases h with | _ => omega;\n    apply?',
            'induction alternative': 'theorem t : True := by\n  first\n  | first | simp | induction h with | _ => omega;\n    apply?',
            'solve head': 'theorem t : True := by\n  first\n  | first | match g with | _ => solve | simp | match h with | _ => omega;\n    apply?',
            'wrapper alternative': 'theorem t : True := by\n  first\n  | first | try simp | match h with | _ => omega;\n    apply?',
            'sequenced alternative': 'theorem t : True := by\n  first\n  | first | simp; omega | match h with | _ => simp;\n    apply?',
            'sequenced alternative plain outer': 'theorem t : True := by\n  match g with\n  | _ => first | simp; omega | match h with | _ => simp;\n    apply?',
            'sequenced alternative wrapper': 'theorem t : True := by\n  first\n  | first | simp; omega | match h with | _ => simp; try\n    apply?',
            'sequenced alternative plain outer wrapper': 'theorem t : True := by\n  match g with\n  | _ => first | simp; omega | match h with | _ => simp; try\n    apply?',
            'branch sequenced pending': 'theorem t : True := by\n  simp; first | simp | match h with | _ => omega; first | match i with | _ => simp;\n    apply?',
            'two part pending': 'theorem t : True := by\n  first | simp | match h with | _ => omega; first | match i with | _ => simp;\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_mixed_same_line_prefixes_count(self) -> None:
        shapes = {
            'seg branch': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => apply?',
            'branch sequenced three part': 'theorem t : True := by\n  simp; first | simp | match h with | _ => omega; first | match i with | _ => apply?',
            'branch sequenced two part': 'theorem t : True := by\n  first | simp | match h with | _ => omega; first | match i with | _ => apply?',
            'match first two part': 'theorem t : True := by\n  first | match h with | _ => omega; first | match i with | _ => apply?',
            'nested opener': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => first | omega | match i with | _ => apply?',
            'sequenced alternative branch': 'theorem t : True := by\n  first\n  | first | simp; omega | match h with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_bodies_stay_exempt(self) -> None:
        shapes = {
            'exact branch': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => exact foo;\n    apply?',
            'exact alternative first': 'theorem t : True := by\n  first\n  | first | exact foo | match h with | _ => omega;\n    apply?',
            'refine branch': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => refine foo;\n    apply?',
            'let alternative': 'theorem t : True := by\n  first\n  | first | let x := 1 | match h with | _ => omega;\n    apply?',
            'sequenced alternative exact branch': 'theorem t : True := by\n  first\n  | first | simp; omega | match h with | _ => exact foo;\n    apply?',
            'sequenced alternative exact plain outer': 'theorem t : True := by\n  match g with\n  | _ => first | simp; omega | match h with | _ => exact foo;\n    apply?',
            'term reference': 'theorem t : True := by\n  first\n  | first | simp | match h with | _ => exact apply?',
            'plain pending no branch': 'theorem t : True := by\n  match g with\n  | _ => simp;\n    apply?',
            'single alternative pending': 'theorem t : True := by\n  first\n  | simp;\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
