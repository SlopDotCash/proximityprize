"""sorry_census must count a bare `apply?` under a pending parent whose branch body is a match-free alternative chain.

`_apply_tactic_position` walks up from an `apply?` to the line that
opens its tactic block. A branch body that is itself a plain
alternative chain (`| first | match g with | _ => first | simp;`)
sequences onward exactly as a plain tactic body does, so an `apply?`
continuing it after the pending separator, under its trailing
wrapper, or filling its next alternative on the same line is in
tactic position and can admit. The walk refused it: a bare
`first`/`solve` branch body was only continued when the remaining
bars carried another match level, and a same-line sequenced branch
prefix discharged only after crossing a further parent.

Term references stay exempt: an alternative opening with
`exact`/`refine` elaborates a term, an alternative chain mixing a
match alternative after plain ones stays with the shapes this walk
refuses, and a plain pending parent with no branch structure
(`| _ => simp;`) stays with the continuation shapes this walk
refuses.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class PlainAltPendingTest(unittest.TestCase):
    def test_plain_alt_pending_parents_count(self) -> None:
        shapes = {
            'seg separator': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp;\n    apply?',
            'seg wrapper': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | try\n    apply?',
            'seg angle-seq': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp <;>\n    apply?',
            'branchseq separator': 'theorem t : True := by\n  simp; first | match g with | _ => first | simp;\n    apply?',
            'plain outer separator': 'theorem t : True := by\n  match g with\n  | _ => first | simp;\n    apply?',
            'plain outer wrapper': 'theorem t : True := by\n  match g with\n  | _ => first | try\n    apply?',
            'solve separator': 'theorem t : True := by\n  first\n  | first | match g with | _ => solve | simp;\n    apply?',
            'multi alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp | omega;\n    apply?',
            'nested direct body': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => first | simp;\n    apply?',
            'match-seg separator': 'theorem t : True := by\n  match g with\n  | _ => simp; first | match h with | _ => first | simp;\n    apply?',
            'paren final': 'theorem t : True := by\n  simp; first | match g with | _ => simp; (first | simp;\n    apply?',
            'brace final': 'theorem t : True := by\n  simp; first | match g with | _ => simp; {first | simp;\n    apply?',
            'paren wrapper final': 'theorem t : True := by\n  simp; first | match g with | _ => simp; (first | try\n    apply?',
            'seq wrapper pending': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp; try\n    apply?',
            'case body': 'theorem t : True := by\n  match g with\n  | _ => case h => first | simp;\n    apply?',
            'bullet segment': 'theorem t : True := by\n  first\n  | · first | match g with | _ => first | simp;\n    apply?',
            'multi pattern': 'theorem t : True := by\n  first\n  | first | match g with | .some x | .none => first | simp;\n    apply?',
            'opener plain-alt part': 'theorem t : True := by\n  first | simp; first | match g with\n  | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_same_line_branch_prefixes_count(self) -> None:
        shapes = {
            'direct body branch': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | match h with | _ => apply?',
            'sequenced direct body': 'theorem t : True := by\n  simp; first | match g with | _ => first | match h with | _ => apply?',
            'plain alt branch': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | apply?',
            'plain alt wrapper': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | try apply?',
            'sequenced plain alt pending': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp; apply?',
            'sequenced match branch': 'theorem t : True := by\n  simp; match g with | _ => apply?',
            'plain outer direct body': 'theorem t : True := by\n  match g with\n  | _ => first | match h with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ['apply?'])

    def test_term_bodies_stay_exempt(self) -> None:
        shapes = {
            'exact alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | exact foo;\n    apply?',
            'refine alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | refine foo;\n    apply?',
            'exact paren alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | exact (simp;\n    apply?',
            'exact paren plain alt': 'theorem t : True := by\n  first\n  | first | match g with | _ => exact (first | simp;\n    apply?',
            'exact sequenced alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp; exact foo;\n    apply?',
            'mixed match alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | simp | match h with | _ => omega;\n    apply?',
            'let alternative': 'theorem t : True := by\n  first\n  | first | match g with | _ => first | let x := 1;\n    apply?',
            'plain pending no branch': 'theorem t : True := by\n  match g with\n  | _ => simp;\n    apply?',
            'single alternative pending': 'theorem t : True := by\n  first\n  | simp;\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == '__main__':
    unittest.main()
