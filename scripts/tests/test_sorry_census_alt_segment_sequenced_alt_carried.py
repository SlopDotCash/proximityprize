"""sorry_census must count a bare `apply?` under an alt-segment sequenced alt-carried match.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When an outer `first`/`solve` alternative segment is
sequenced into a nested alternative carrying a match-family opener —
`first | simp; first | match g with | _ => apply?`, the same with the
alternative lines, the opener branches, or the branch body on the
following lines — the bare `apply?` in that branch is in tactic position
and can admit. `_tactic_prefix` accepts only a match opener ending at a
branch `=>`, a line opening with the alternative head, or a plain
sequence ending at `;`, and the parent walk accepts only a lone opener
or plain branch parents, so every alt-segment sequenced alt-carried
match read as a term reference and slipped the census.

Term references stay exempt: an opener after `exact`, a branch body
opening with `exact`/`refine`, a term match inside parentheses
(including across lines and under an exact branch), a `let`-term
sequence, and `exact apply?` elaborate no admission and must not count.
The parent walk discharges a crossed alt-segment chain only at the
tactic start that opened the block, so a term match nested under a
tactic branch stays exempt too. Sibling shapes (a sequenced plain
match, a plain sequenced alt-carried opener, a plain alt-carried
opener, and the bulleted form the sibling branch-alternative patches
already count) stay uncounted here.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class AltSegmentSequencedAltCarriedTest(unittest.TestCase):
    def test_alt_segment_sequenced_alt_carried_matches_count(self) -> None:
        shapes = {
            "alt segment sequenced alt carried match": "theorem t : True := by first | simp; first | match g with | _ => apply?",
            "angle sequenced": "theorem t : True := by first | simp <;> first | match g with | _ => apply?",
            "solve outer": "theorem t : True := by solve | simp; first | match g with | _ => apply?",
            "solve inner": "theorem t : True := by first | simp; solve | match g with | _ => apply?",
            "cases inner": "theorem t : True := by first | simp; first | cases g with | _ => apply?",
            "induction inner": "theorem t : True := by first | simp; first | induction g with | _ => apply?",
            "fun_induction inner": "theorem t : True := by first | simp; first | fun_induction g with | _ => apply?",
            "second alt segment": "theorem t : True := by first | simp | simp; first | match g with | _ => apply?",
            "second branch": "theorem t : True := by first | simp; first | match g with | a => simp | _ => apply?",
            "try inner alt body": "theorem t : True := by first | simp; first | try match g with | _ => apply?",
            "try sequenced segment": "theorem t : True := by first | simp; try first | match g with | _ => apply?",
            "set_option inner": "theorem t : True := by first | simp; first | set_option foo true in match g with | _ => apply?",
            "set_option sequenced segment": "theorem t : True := by first | simp; set_option foo true in first | match g with | _ => apply?",
            "nested alt carried match": "theorem t : True := by first | simp; first | match g with | _ => match h with | _ => apply?",
            "multi pattern branch": "theorem t : True := by first | simp; first | match g with | .some x | .none => apply?",
            "pattern arguments": "theorem t : True := by first | simp; first | match g with | .some x => apply?",
            "scrutinee brackets": "theorem t : True := by first | simp; first | match g [x] with | _ => apply?",
            "bracket arguments segment": "theorem t : True := by first | simp [foo, bar]; first | match g with | _ => apply?",
            "parenthesized": "theorem t : True := by (first | simp; first | match g with | _ => apply?)",
            "all_goals outer": "theorem t : True := by all_goals first | simp; first | match g with | _ => apply?",
            "wrapper sequenced segment": "theorem t : True := by first | simp; all_goals first | match g with | _ => apply?",
            "show_term outer": "theorem t : True := by show_term first | simp; first | match g with | _ => apply?",
            "repeat outer": "theorem t : True := by repeat first | simp; first | match g with | _ => apply?",
            "tactic quotation": "theorem t : True := by exact `(tactic| first | simp; first | match g with | _ => apply?)",
            "twice sequenced": "theorem t : True := by first | simp; simp; first | match g with | _ => apply?",
            "outer try segment": "theorem t : True := by first | try simp; first | match g with | _ => apply?",
            "alt lines": "theorem t : True := by\n  first\n  | simp; first | match g with | _ => apply?",
            "alt lines second segment": "theorem t : True := by\n  first\n  | simp\n  | simp; first | match g with | _ => apply?",
            "alt lines branch lines": "theorem t : True := by\n  first\n  | simp; first | match g with\n  | _ => apply?",
            "alt head on by line branch lines": "theorem t : True := by first\n  | simp; first | match g with\n  | _ => apply?",
            "alt head on by line alt segment": "theorem t : True := by first\n  | simp; first | match g with | _ => apply?",
            "opener branches follow": "theorem t : True := by\n  first | simp; first | match g with\n  | _ => apply?",
            "by line opener branches follow": "theorem t : True := by first | simp; first | match g with\n  | _ => apply?",
            "branch body next line": "theorem t : True := by\n  first | simp; first | match g with | _ =>\n    apply?",
            "by line branch body next line": "theorem t : True := by first | simp; first | match g with | _ =>\n  apply?",
            "nested match branches follow": "theorem t : True := by\n  first | simp; first | match g with | _ => match h with\n  | _ => apply?",
            "multi pattern branches follow": "theorem t : True := by\n  first | simp; first | match g with | .some x | .none =>\n    apply?",
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "exact outer": "theorem t : True := by exact (first | simp; first | match g with | _ => apply?)",
            "exact inner match": "theorem t : True := by first | simp; first | exact match g with | _ => apply?",
            "exact branch apply": "theorem t : True := by first | simp; first | match g with | _ => exact apply?",
            "refine branch apply": "theorem t : True := by first | simp; first | match g with | _ => refine apply?",
            "exact sequenced segment": "theorem t : True := by first | simp; exact first | match g with | _ => apply?",
            "let term sequence": "theorem t : True := by exact (let x := 1; first | match g with | _ => apply?)",
            "let alt segment": "theorem t : True := by first | let x := 1; first | match g with | _ => apply?",
            "term paren alt segment": "theorem t : True := by exact (\n  first | simp; first | match g with | _ => apply?)",
            "term paren branch body next line": "theorem t : True := by exact (\n  first | simp; first | match g with | _ =>\n    apply?)",
            "term paren alt lines": "theorem t : True := by exact (\n  first\n  | simp; first | match g with | _ => apply?)",
            "term paren branch lines": "theorem t : True := by exact (\n  first\n  | simp; first | match g with\n  | _ => apply?)",
            "exact branch term alt segment": "theorem t : True := by match g with | _ => exact\n  first | simp; first | match h with | _ => apply?",
            "exact branch term alt lines": "theorem t : True := by match g with | _ => exact\n  first\n  | simp; first | match h with | _ => apply?",
            "def term": "def f : Nat := first | simp; first | match g with | _ => apply?",
            "exact apply sequenced": "theorem t : True := by first | simp; exact apply?",
            "exact parenthesis in alt segment": "theorem t : True := by first | simp; first | match g with | _ => exact (first | match h with | _ => apply?)",
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), [])


if __name__ == "__main__":
    unittest.main()
