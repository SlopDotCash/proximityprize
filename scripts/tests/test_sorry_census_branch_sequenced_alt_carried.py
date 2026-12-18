"""sorry_census must count a bare `apply?` under a branch-sequenced alt-carried match.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When a sequenced alt-carried match has a branch body
that itself sequences into another alt-carried match — `simp; first |
match g with | _ => simp; first | match h with | _ => apply?`, the same
under an outer alternative segment, with the inner branches or branch
body on the following lines, or under a bullet — the bare `apply?` in
that branch is in tactic position and can admit. `_tactic_prefix`
accepts only a match opener ending at a branch `=>`, a line opening
with the alternative head, or a plain sequence ending at `;`, and the
parent walk accepts only a lone opener or plain branch parents, so
every branch-sequenced alt-carried match read as a term reference and
slipped the census.

Term references stay exempt: an opener after `exact`, a branch body
opening with `exact`/`refine`, a term match inside parentheses
(including across lines and under an exact branch), a `let` sequence,
and `exact apply?` elaborate no admission and must not count. The
parent walk discharges a crossed branch-sequenced chain only at the
tactic start that opened the block, so a term match nested under a
tactic branch stays exempt too. Sibling shapes (a sequenced plain
match, a plain sequenced alt-carried opener, a plain alt-carried
opener, an alt-segment sequenced alt-carried match, and the bulleted
alt-segment form the sibling branch-alternative patches already count)
stay uncounted here.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class BranchSequencedAltCarriedTest(unittest.TestCase):
    def test_branch_sequenced_alt_carried_matches_count(self) -> None:
        shapes = {
 "seq alt branch seq altcarried":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "altseg seq alt branch seq":"theorem t : True := by first | simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "second branch seq":"theorem t : True := by simp; first | match g with | a => simp | _ => simp; first | match h with | _ => apply?",
 "angle branch seq":"theorem t : True := by simp; first | match g with | _ => simp <;> first | match h with | _ => apply?",
 "cases branch seq":"theorem t : True := by simp; first | cases g with | _ => simp; first | match h with | _ => apply?",
 "inner branches follow":"theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with\n  | _ => apply?",
 "inner body next line":"theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ =>\n    apply?",
 "bulleted seq alt branch seq":"theorem t : True := by\n  \u00b7 simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "try branch seq":"theorem t : True := by simp; first | match g with | _ => try simp; first | match h with | _ => apply?",
 "solve outer branch seq":"theorem t : True := by simp; solve | match g with | _ => simp; first | match h with | _ => apply?",
 "nested deeper":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ => simp; first | match i with | _ => apply?",
 "parenthesized":"theorem t : True := by (simp; first | match g with | _ => simp; first | match h with | _ => apply?)",
 "multi pattern inner":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | .some x | .none => apply?",
 "induction inner branch":"theorem t : True := by simp; first | match g with | _ => simp; first | induction h with | _ => apply?",
 "branch seq solve inner":"theorem t : True := by simp; first | match g with | _ => simp; solve | match h with | _ => apply?",
 "branch twice sequenced":"theorem t : True := by simp; first | match g with | _ => simp; simp; first | match h with | _ => apply?",
 "branch seq cases inner":"theorem t : True := by simp; first | match g with | _ => simp; first | cases h with | _ => apply?",
 "tactic quotation":"theorem t : True := by exact `(tactic| simp; first | match g with | _ => simp; first | match h with | _ => apply?)",
 "branch seq nested altcarried":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ => match i with | _ => apply?",
 "alt lines altseg branch seq":"theorem t : True := by\n  first\n  | simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "fun_induction inner":"theorem t : True := by simp; first | match g with | _ => simp; first | fun_induction h with | _ => apply?",
 "fun_induction outer":"theorem t : True := by simp; first | fun_induction g with | _ => simp; first | match h with | _ => apply?",
 "second alt segment outer":"theorem t : True := by first | simp | simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "try sequenced segment":"theorem t : True := by simp; try first | match g with | _ => simp; first | match h with | _ => apply?",
 "try inner alt body":"theorem t : True := by simp; first | try match g with | _ => simp; first | match h with | _ => apply?",
 "set_option inner":"theorem t : True := by simp; first | set_option foo true in match g with | _ => simp; first | match h with | _ => apply?",
 "set_option sequenced segment":"theorem t : True := by simp; set_option foo true in first | match g with | _ => simp; first | match h with | _ => apply?",
 "all_goals outer":"theorem t : True := by all_goals simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "wrapper sequenced segment":"theorem t : True := by simp; all_goals first | match g with | _ => simp; first | match h with | _ => apply?",
 "show_term outer":"theorem t : True := by show_term simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "repeat outer":"theorem t : True := by repeat simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "twice sequenced outer":"theorem t : True := by simp; simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "pattern arguments inner":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | .some x => apply?",
 "scrutinee brackets inner":"theorem t : True := by simp; first | match g with | _ => simp; first | match h [x] with | _ => apply?",
 "bracket arguments segment":"theorem t : True := by simp [foo, bar]; first | match g with | _ => simp; first | match h with | _ => apply?",
 "by line inner branches follow":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with\n  | _ => apply?",
 "by line inner body next line":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ =>\n  apply?",
 "alt head on by line branch seq":"theorem t : True := by first\n  | simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "alt lines second segment branch seq":"theorem t : True := by\n  first\n  | simp\n  | simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "inner multi pattern branches follow":"theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | .some x | .none =>\n    apply?",
            "branch seq paren inner": "theorem t : True := by simp; first | match g with | _ => simp; (first | match h with | _ => apply?)",
            "branch seq brace inner": "theorem t : True := by simp; first | match g with | _ => simp; { first | match h with | _ => apply? }",
            "branch seq paren inner branches follow": "theorem t : True := by\n  simp; first | match g with | _ => simp; (first | match h with\n  | _ => apply?)",
            "branch seq paren inner body next line": "theorem t : True := by\n  simp; first | match g with | _ => simp; (first | match h with | _ =>\n    apply?)",
            "altseg branch seq paren inner": "theorem t : True := by first | simp; first | match g with | _ => simp; (first | match h with | _ => apply?)",
            "branch seq paren solve inner": "theorem t : True := by simp; first | match g with | _ => simp; (solve | match h with | _ => apply?)",
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
 "exact outer":"theorem t : True := by exact (simp; first | match g with | _ => simp; first | match h with | _ => apply?)",
 "exact inner match":"theorem t : True := by simp; first | match g with | _ => simp; first | exact match h with | _ => apply?",
 "exact inner branch apply":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ => exact apply?",
 "refine inner branch apply":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ => refine apply?",
 "exact sequenced in branch":"theorem t : True := by simp; first | match g with | _ => exact first | match h with | _ => apply?",
 "exact branch seq paren":"theorem t : True := by simp; first | match g with | _ => exact (simp; first | match h with | _ => apply?)",
 "let branch seq":"theorem t : True := by simp; first | match g with | _ => let x := 1; first | match h with | _ => apply?",
 "let sequenced segment":"theorem t : True := by let x := 1; first | match g with | _ => simp; first | match h with | _ => apply?",
 "term paren branch seq":"theorem t : True := by exact (\n  simp; first | match g with | _ => simp; first | match h with | _ => apply?)",
 "term paren body next line":"theorem t : True := by exact (\n  simp; first | match g with | _ => simp; first | match h with | _ =>\n    apply?)",
 "term paren alt lines":"theorem t : True := by exact (\n  first\n  | simp; first | match g with | _ => simp; first | match h with | _ => apply?)",
 "exact branch term branch seq":"theorem t : True := by match g with | _ => exact\n  simp; first | match h with | _ => simp; first | match i with | _ => apply?",
 "exact branch term alt lines":"theorem t : True := by match g with | _ => exact\n  first\n  | simp; first | match h with | _ => simp; first | match i with | _ => apply?",
 "def term":"def f : Nat := simp; first | match g with | _ => simp; first | match h with | _ => apply?",
 "exact apply sequenced":"theorem t : True := by simp; first | match g with | _ => simp; exact apply?",
 "exact parenthesis in inner branch":"theorem t : True := by simp; first | match g with | _ => simp; first | match h with | _ => exact (first | match i with | _ => apply?)",
            "exact paren inner": "theorem t : True := by simp; first | match g with | _ => simp; exact (first | match h with | _ => apply?)",
            "term paren branch seq paren inner": "theorem t : True := by exact (\n  simp; first | match g with | _ => simp; (first | match h with | _ => apply?))",
            "exact branch paren seq": "theorem t : True := by simp; first | match g with | _ => exact (simp; first | match h with | _ => apply?)",
            "def paren inner": "def f : Nat := simp; first | match g with | _ => simp; (first | match h with | _ => apply?)",
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), [])


if __name__ == "__main__":
    unittest.main()
