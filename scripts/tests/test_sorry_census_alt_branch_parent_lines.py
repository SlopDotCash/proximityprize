"""sorry_census must count a bare `apply?` under an alt-branch parent line.

`_apply_tactic_position` walks up from an `apply?` to the line that
opens its tactic block. When the branch carrying the `apply?` sits
under a parent line the older walks refuse to cross — a plain
alt-carried branch parent whose branch body continues on the
following line (`first | match g with | _ =>` then `simp; first |
match h with | _ => apply?`), a branch body sequenced with its
separator or wrapper pending at the end of the line (`... | _ =>
simp;` then `first | match h with | _ => apply?`), an outer branch
line carrying an alt-carried opener whose inner branches follow, a
bulleted or wrapper-led alt-carried opener, or an alternative
segment carrying a match opener (`first` then `| match g with` then
`| _ => apply?`) — the bare `apply?` in that branch is in tactic
position and can admit. `_tactic_prefix` accepts only a match opener
ending at a branch `=>`, a line opening with the alternative head,
a plain sequence ending at `;`, or a branch-sequenced alt-carried
chain, and the parent walk accepts only a lone opener, a plain
branch parent, or a branch-sequenced chain, so every alt-branch
parent line read as a term reference and slipped the census.

Term references stay exempt: an opener after `exact`, a branch body
opening with `exact`/`refine` (including after a pending separator
or wrapper), a term match inside parentheses (including across
lines), a `let` sequence, and `exact apply?` elaborate no admission
and must not count. The parent walk discharges a crossed alt-branch
parent only at the tactic start that opened the block, so a term
match nested under a tactic branch stays exempt too. Sibling shapes
(a sequenced alt-carried branch parent, a plain alt-carried opener
under a case header, an alt-segment sequenced alt-carried match,
and the branch-sequenced alt-carried chains) stay uncounted here.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class AltBranchParentLinesTest(unittest.TestCase):
    def test_alt_branch_parent_lines_count(self) -> None:
        shapes = {
            'A2 plain altcarried branch body next line': 'theorem t : True := by\n  first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'A4 case body lines': 'theorem t : True := by\n  case h =>\n    first | match g with | _ =>\n      simp; first | match h with | _ => apply?',
            'A7 branch body next line plain inner seq': 'theorem t : True := by\n  simp; first | match g with | _ =>\n    simp; match h with | _ => apply?',
            'A8 branch body next line altcarried only': 'theorem t : True := by\n  simp; first | match g with | _ =>\n    first | match h with | _ => apply?',
            'B1 semicolon eol altcarried next': 'theorem t : True := by\n  simp; first | match g with | _ => simp;\n    first | match h with | _ => apply?',
            'B2 angle eol altcarried next': 'theorem t : True := by\n  simp; first | match g with | _ => simp <;>\n    first | match h with | _ => apply?',
            'B3 angle eol branches follow': 'theorem t : True := by\n  simp; first | match g with | _ => simp <;>\n    first | match h with\n    | _ => apply?',
            'B6 semicolon eol plain match next': 'theorem t : True := by\n  simp; first | match g with | _ => simp;\n    match h with | _ => apply?',
            'C3 outer branches follow inner branches follow': 'theorem t : True := by\n  simp; first | match g with\n  | _ => simp; first | match h with\n    | _ => apply?',
            'D8 plain outer branch body next line': 'theorem t : True := by\n  simp; match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'E2 bullet plain altcarried branches follow': 'theorem t : True := by\n  · first | match g with\n    | _ => apply?',
            'E4 alt lines segment match branches follow': 'theorem t : True := by\n  first\n  | match g with\n  | _ => apply?',
            'E8 bullet plain altcarried branch seq': 'theorem t : True := by\n  · first | match g with\n    | _ => simp; first | match h with | _ => apply?',
            'E9 alt lines second segment match branches follow': 'theorem t : True := by\n  first\n  | simp\n  | match g with\n  | _ => apply?',
            'E10 case altcarried branch seq branches follow': 'theorem t : True := by\n  case h => first | match g with\n    | _ => simp; first | match h with | _ => apply?',
            'G1 alt lines branchseq split body': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'G2 alt lines second seg branchseq split': 'theorem t : True := by\n  first\n  | simp\n  | simp; first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'G3 altseg outer branches follow branchseq': 'theorem t : True := by\n  first | simp; first | match g with\n  | _ => simp; first | match h with | _ => apply?',
            'H3 try branch body next line': 'theorem t : True := by\n  simp; first | match g with | _ => try\n    simp; first | match h with | _ => apply?',
            'H4 all_goals case branchseq': 'theorem t : True := by\n  all_goals case h =>\n    simp; first | match g with | _ =>\n      simp; first | match h with | _ => apply?',
            'I3 angle second branch branches follow': 'theorem t : True := by\n  simp; first | match g with\n  | a => simp\n  | _ => simp <;> first | match h with\n    | _ => apply?',
            'P1 solve outer body next': 'theorem t : True := by\n  solve | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'P1 cases plain outer body next': 'theorem t : True := by\n  first | cases g with | _ =>\n    simp; first | match h with | _ => apply?',
            'P1 second branch plain outer': 'theorem t : True := by\n  first | match g with | a => simp | _ =>\n    simp; first | match h with | _ => apply?',
            'P1 bullet plain outer body next': 'theorem t : True := by\n  · first | match g with | _ =>\n      simp; first | match h with | _ => apply?',
            'P4 plain outer semi pending': 'theorem t : True := by\n  first | match g with | _ => simp;\n    first | match h with | _ => apply?',
            'P4 plain outer angle pending': 'theorem t : True := by\n  first | match g with | _ => simp <;>\n    simp; first | match h with | _ => apply?',
            'P4 pending apply alone': 'theorem t : True := by\n  simp; first | match g with | _ => simp;\n    apply?',
            'P4 pending branches follow plain inner': 'theorem t : True := by\n  first | match g with | _ => simp;\n    match h with\n    | _ => apply?',
            'P4 pending twice sequenced body': 'theorem t : True := by\n  simp; first | match g with | _ => simp; simp;\n    first | match h with | _ => apply?',
            'P2 bullet solve opener branches follow': 'theorem t : True := by\n  · solve | match g with\n    | _ => apply?',
            'P2 bullet opener body next line': 'theorem t : True := by\n  · first | match g with | _ =>\n      apply?',
            'P2 bullet cases opener branches follow': 'theorem t : True := by\n  · first | cases g with\n    | _ => apply?',
            'P3 segment cases opener': 'theorem t : True := by\n  first\n  | cases g with\n  | _ => apply?',
            'P3 segment induction opener': 'theorem t : True := by\n  solve\n  | induction g with\n  | _ => apply?',
            'P5 plain outer branches follow inner follow': 'theorem t : True := by\n  first | match g with\n  | _ => simp; first | match h with\n    | _ => apply?',
            'P5 case outer branches follow inner follow': 'theorem t : True := by\n  case h => first | match g with\n  | _ => simp; first | match h with\n    | _ => apply?',
            'P5 bullet outer branches follow inner follow': 'theorem t : True := by\n  · first | match g with\n    | _ => simp; first | match h with\n      | _ => apply?',
            'P7 all_goals pending': 'theorem t : True := by\n  first | match g with | _ => all_goals\n    simp; first | match h with | _ => apply?',
            'P7 focus pending': 'theorem t : True := by\n  simp; first | match g with | _ => focus\n    first | match h with | _ => apply?',
            'WC focus case branchseq': 'theorem t : True := by\n  focus case h =>\n    simp; first | match g with | _ =>\n      simp; first | match h with | _ => apply?',
            'WC bullet case body next': 'theorem t : True := by\n  · case h =>\n      first | match g with | _ =>\n        simp; first | match h with | _ => apply?',
            'SEG segment branch parent inner follow': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ =>\n    simp; first | match h with\n    | _ => apply?',
            'SEG segment plain branch parent': 'theorem t : True := by\n  first\n  | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'D8 plain match branch parent branches follow': 'theorem t : True := by\n  simp; match g with | _ =>\n    first | match h with\n    | _ => apply?',
            'A2 nested plain parents': 'theorem t : True := by\n  first | match g with | _ =>\n    first | match h with | _ =>\n      simp; first | match i with | _ => apply?',
            'E8 bullet apply on branch line plain inner': 'theorem t : True := by\n  · first | match g with\n    | _ => first | match h with | _ => apply?',
            'E8 case apply on branch line seq inner': 'theorem t : True := by\n  case h => first | match g with\n    | _ => simp; first | match h with | _ => apply?',
            'paren inner under plain parent': 'theorem t : True := by\n  first | match g with | _ =>\n    (simp; first | match h with | _ => apply?)',
            'brace inner under plain parent': 'theorem t : True := by\n  first | match g with | _ =>\n    { simp; first | match h with | _ => apply? }',
            'byline alt head segment opener': 'theorem t : True := by first\n  | match g with\n  | _ => apply?',
            'P5 body next line': 'theorem t : True := by\n  simp; first | match g with\n  | _ => simp; first | match h with\n    apply?',
            'branchseq match inner split': 'theorem t : True := by\n  simp; first | match g with | _ =>\n    simp; first | match h with | _ =>\n      simp; match i with | _ => apply?',
            'wrapper led branch parent': 'theorem t : True := by\n  all_goals first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'segment seq match branch parent': 'theorem t : True := by\n  first\n  | simp; match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'segment altcarried opener': 'theorem t : True := by\n  first\n  | first | match g with\n  | _ => apply?',
            'pending match open body': 'theorem t : True := by\n  simp; match g with | _ => simp;\n    first | match h with | _ => apply?',
            'pending altcarried open body branches': 'theorem t : True := by\n  match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'bullet case branch parent same line': 'theorem t : True := by\n  · case h => first | match g with | _ =>\n      simp; first | match h with | _ => apply?',
            'solve segment opener': 'theorem t : True := by\n  solve\n  | match g with\n  | _ => apply?',
            'P1 try led plain parent': 'theorem t : True := by\n  try first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'pending solve inner': 'theorem t : True := by\n  first | match g with | _ => simp;\n    solve | match h with | _ => apply?',
            'quotation plain parent': 'theorem t : True := by exact `(tactic| first | match g with | _ =>\n  simp; first | match h with | _ => apply?)',
            'focus plain parent body next': 'theorem t : True := by\n  focus first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'multi pattern plain parent': 'theorem t : True := by\n  first | match g with | .some x | .none =>\n    simp; first | match h with | _ => apply?',
            'scrutinee brackets plain parent': 'theorem t : True := by\n  first | match g [x] with | _ =>\n    simp; first | match h with | _ => apply?',
            'set_option plain parent': 'theorem t : True := by\n  set_option foo true in first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'fun_induction plain parent': 'theorem t : True := by\n  first | fun_induction g with | _ =>\n    simp; first | match h with | _ => apply?',
            'pending under case': 'theorem t : True := by\n  case h =>\n    first | match g with | _ => simp;\n      first | match h with | _ => apply?',
            'pending second segment': 'theorem t : True := by\n  first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with | _ => apply?',
            'bullet pending': 'theorem t : True := by\n  · first | match g with | _ => simp;\n      first | match h with | _ => apply?',
            'wrapper pending repeat': 'theorem t : True := by\n  first | match g with | _ => repeat\n    simp; first | match h with | _ => apply?',
            'branch carrying solve inner': 'theorem t : True := by\n  first | match g with\n  | _ => simp; solve | match h with\n    | _ => apply?',
            'branch carrying cases inner': 'theorem t : True := by\n  first | match g with\n  | _ => simp; first | cases h with\n    | _ => apply?',
            'case prime plain parent': "theorem t : True := by\n  case' h =>\n    first | match g with | _ =>\n      simp; first | match h with | _ => apply?",
            'nested bullet plain parents': 'theorem t : True := by\n  · first | match g with | _ =>\n      · simp; first | match h with | _ => apply?',
            'quotation segment opener': 'theorem t : True := by exact `(tactic| first\n  | match g with\n  | _ => apply?)',
            'quotation pending': 'theorem t : True := by exact `(tactic| first | match g with | _ => simp;\n  first | match h with | _ => apply?)',
            'pending angle apply alone': 'theorem t : True := by\n  first | match g with | _ => simp <;>\n    apply?',
            'plain parent inner body next': 'theorem t : True := by\n  first | match g with | _ =>\n    simp; first | match h with | _ =>\n      apply?',
            'segment branch parent apply alone': 'theorem t : True := by\n  first\n  | simp; first | match g with | _ =>\n    apply?',
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            'X exact paren plain parent': 'theorem t : True := by exact (\n  first | match g with | _ =>\n    simp; first | match h with | _ => apply?)',
            'X exact branch body next': 'theorem t : True := by\n  first | match g with | _ => exact\n    simp; first | match h with | _ => apply?',
            'X refine branch body next': 'theorem t : True := by\n  simp; first | match g with | _ => refine\n    first | match h with | _ => apply?',
            'X let pending': 'theorem t : True := by\n  simp; first | match g with | _ => let x := 1;\n    first | match h with | _ => apply?',
            'X exact pending': 'theorem t : True := by\n  simp; first | match g with | _ => exact simp;\n    first | match h with | _ => apply?',
            'X exact segment opener': 'theorem t : True := by\n  first\n  | exact match g with\n  | _ => apply?',
            'X exact byline match parent': 'theorem t : True := by exact match g with | _ =>\n  first | match h with | _ => apply?',
            'X def plain parent': 'def f : Nat :=\n  first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'X exact bullet opener': 'theorem t : True := by exact (\n  · first | match g with\n    | _ => apply?)',
            'X exact case opener branches': 'theorem t : True := by\n  case h => exact\n    first | match g with\n    | _ => apply?',
            'X term paren segment': 'theorem t : True := by exact (\n  first\n  | match g with\n  | _ => apply?)',
            'X exact inner altcarried': 'theorem t : True := by\n  first | match g with | _ =>\n    exact first | match h with | _ => apply?',
            'X exact branch seq pending term': 'theorem t : True := by\n  match g with | _ => exact\n    simp; first | match h with | _ => simp;\n      first | match i with | _ => apply?',
            'X refine segment branch': 'theorem t : True := by\n  first\n  | match g with | _ => refine\n    simp; first | match h with | _ => apply?',
            'X wrapper pending exact body': 'theorem t : True := by\n  first | match g with | _ => try\n    exact first | match h with | _ => apply?',
            'X pending let body': 'theorem t : True := by\n  first | match g with | _ => simp;\n    let x := 1; first | match h with | _ => apply?',
            'X branch carrying exact inner': 'theorem t : True := by\n  first | match g with\n  | _ => simp; exact match h with\n    | _ => apply?',
            'X segment opener exact branch': 'theorem t : True := by\n  first\n  | match g with\n  | _ => exact apply?',
            'X plain parent refine inner': 'theorem t : True := by\n  first | match g with | _ =>\n    refine first | match h with | _ => apply?',
            'X def segment opener': 'def f : Nat :=\n  first\n  | match g with\n  | _ => apply?',
            'X term paren pending': 'theorem t : True := by exact (\n  first | match g with | _ => simp;\n    first | match h with | _ => apply?)',
            'X term paren branch carrying': 'theorem t : True := by exact (\n  first | match g with\n  | _ => simp; first | match h with\n    | _ => apply?)',
            'X exact wrapper case': 'theorem t : True := by\n  all_goals case h => exact\n    simp; first | match g with | _ =>\n      simp; first | match h with | _ => apply?',
            'X let plain parent': 'theorem t : True := by\n  let x := 1; first | match g with | _ =>\n    simp; first | match h with | _ => apply?',
            'X exact segment branch parent': 'theorem t : True := by\n  first\n  | match g with | _ => exact\n    simp; first | match h with | _ => apply?',
            'X refine pending': 'theorem t : True := by\n  first | match g with | _ => refine simp;\n    first | match h with | _ => apply?',
            'X exact bullet pending': 'theorem t : True := by exact (\n  · first | match g with | _ => simp;\n      first | match h with | _ => apply?)',
            'X def wrapper pending': 'def f : Nat :=\n  first | match g with | _ => try\n    simp; first | match h with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), [])


if __name__ == "__main__":
    unittest.main()
