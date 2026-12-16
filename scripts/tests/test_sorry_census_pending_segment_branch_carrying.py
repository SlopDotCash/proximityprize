"""sorry_census must count a bare `apply?` under a pending segment, a non-bare alternative head, or a case-led branch-carrying line.

`_apply_tactic_position` walks up from an `apply?` to the line that
opens its tactic block. Four parent geometries slipped that walk:

- An alternative segment whose branch body ends at a wrapper head
  (`| first | match g with | _ => try`) leaves the wrapper body to
  the following line, like the separator-pending segment; the
  segment classifier recognised only the separator form.
- A segment-pending, segment-opener, or segment-branch line owes
  the enclosing alternative head, but the walk discharged that debt
  only at a bare `first`/`solve` line, so a head behind a
  `case`/`next` header, a plain sequence, or a bullet/wrapper lead
  (`case h => first`, `simp; first`) never discharged it. A plain
  alt-carried segment branch carrying the `apply?` itself
  (`| first | match g with | _ => apply?`) owed the same head and
  was never crossed at all.
- A branch-sequenced chain ending at a wrapper head
  (`simp; first | match g with | _ => simp; first | match h with
  | _ => try`) was refused by the wrapper-pending classifier,
  which allowed only plain segments before the final branch.
- A branch line carrying an alt-carried opener (`| _ => simp;
  first | match h with`) owes its outer opener. Under a plain
  match-family opener at the inner branch's own indent the walk
  blocked discharge the older walk allowed, and under a
  `case`/`next`-led opener it never discharged at all.

Term references stay exempt: branch bodies opening with
`exact`/`refine`, a `let` body, and term match arms elaborate no
admission and must not count. Sibling shapes (a plain match
segment branch, a sequenced case outer, a branch-carrying line
above a deeper inner branch under a plain opener, and the
branch-sequenced alt-carried chains) stay uncounted here.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class PendingSegmentBranchCarryingTest(unittest.TestCase):
    def test_pending_segment_branch_carrying_lines_count(self) -> None:
        shapes = {
            'L1f seg wrapper-pending inner branches follow': 'theorem t : True := by\n  first\n  | simp\n  | first | match g with | _ => try\n    first | match h with\n    | _ => apply?',
            'L1g seg wrapper-pending apply alone': 'theorem t : True := by\n  first\n  | first | match g with | _ => try\n    apply?',
            'L1l seg-pending case head': 'theorem t : True := by\n  case h => first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'L1m seg-pending seq head': 'theorem t : True := by\n  simp; first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'L1o seg-pending bullet head': 'theorem t : True := by\n  · first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'L1s seg-pending wrapper all_goals': 'theorem t : True := by\n  first\n  | simp\n  | first | match g with | _ => all_goals\n    first | match h with\n    | _ => apply?',
            'L2c case branch-carrying equal': 'theorem t : True := by\n  case h => match g with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2o next branch-carrying equal': 'theorem t : True := by\n  next => match g with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L3e branchseq wrapper pending apply alone': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try\n    apply?',
            'L3f branchseq wrapper pending inner': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try\n    first | match i with | _ => apply?',
            'L3g branchseq wrapper pending branches': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => all_goals\n    first | match i with\n    | _ => apply?',
            'L3t branchseq pending wrapper focus': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => focus\n    apply?',
            'F1a seg wrapper repeat': 'theorem t : True := by\n  first\n  | simp\n  | first | match g with | _ => repeat\n    first | match h with\n    | _ => apply?',
            'F1b seg wrapper focus apply alone': 'theorem t : True := by\n  first\n  | first | match g with | _ => focus\n    apply?',
            'F1c seg wrapper plain match': 'theorem t : True := by\n  first\n  | simp\n  | match g with | _ => try\n    match h with\n    | _ => apply?',
            'F1d seg wrapper seq': 'theorem t : True := by\n  first\n  | simp\n  | simp; first | match g with | _ => try\n    first | match h with\n    | _ => apply?',
            'F1e seg wrapper branchseq': 'theorem t : True := by\n  first\n  | simp\n  | simp; first | match g with | _ => simp; first | match h with | _ => try\n    first | match i with\n    | _ => apply?',
            'F1f seg wrapper double wrapper': 'theorem t : True := by\n  first\n  | first | match g with | _ => try all_goals\n    apply?',
            'F1g seg wrapper body next': 'theorem t : True := by\n  first\n  | first | match g with | _ => try\n    first | match h with | _ =>\n      apply?',
            'F1h seg wrapper solve head': 'theorem t : True := by\n  solve\n  | first | match g with | _ => try\n    apply?',
            'F2a case solve head segpending': 'theorem t : True := by\n  case h => solve\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'F2b next head segpending': 'theorem t : True := by\n  next => first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'F2c angle seq head segpending': 'theorem t : True := by\n  simp <;> first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'F2d wrapper head segpending': 'theorem t : True := by\n  try first\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'F2e bullet solve head segpending': 'theorem t : True := by\n  · solve\n  | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'F2f seq head seg-opener': 'theorem t : True := by\n  simp; first\n  | simp\n  | match g with\n  | _ => apply?',
            'F2g case head seg-opener': 'theorem t : True := by\n  case h => first\n  | simp\n  | match g with\n  | _ => apply?',
            'F2h bullet head seg-opener': 'theorem t : True := by\n  · first\n  | simp\n  | match g with\n  | _ => apply?',
            'F2i seq head seg-branch': 'theorem t : True := by\n  simp; first\n  | simp\n  | first | match g with | _ => apply?',
            'F2j case head seg wrapper-pending': 'theorem t : True := by\n  case h => first\n  | first | match g with | _ => try\n    apply?',
            'F2l head first-seg same line segpending': 'theorem t : True := by\n  first | simp\n  | first | match g with | _ => simp;\n    first | match h with\n    | _ => apply?',
            'F3d case bc body next': 'theorem t : True := by\n  case h => match g with\n  | _ => simp; first | match h with\n  | _ =>\n    apply?',
            'F3f case bc altcarried only': 'theorem t : True := by\n  case h => match g with\n  | _ => first | match h with\n  | _ => apply?',
            'F3g case bc two levels': 'theorem t : True := by\n  case h => match g with\n  | _ => simp; first | match h with\n  | _ => simp; first | match i with\n  | _ => apply?',
            'F3h case bc angle': 'theorem t : True := by\n  case h => match g with\n  | _ => simp <;> first | match h with\n  | _ => apply?',
            'F3j case bc deeper inner': 'theorem t : True := by\n  case h => match g with\n  | _ => simp; first | match h with\n    | _ => apply?',
            'F3n case bc second branch': 'theorem t : True := by\n  case h => match g with\n  | a => simp\n  | _ => simp; first | match h with\n  | _ => apply?',
            'F4a branchseq wrapper repeat': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => repeat\n    apply?',
            'F4b plain branchseq wrapper': 'theorem t : True := by\n  simp; match g with | _ => simp; match h with | _ => try\n    apply?',
            'F4c mixed branchseq wrapper': 'theorem t : True := by\n  simp; match g with | _ => simp; first | match h with | _ => try\n    apply?',
            'F4d branchseq wrapper double': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try all_goals\n    apply?',
            'F4e branchseq wrapper case outer': 'theorem t : True := by\n  case h =>\n    simp; first | match g with | _ => simp; first | match h with | _ => try\n      apply?',
            'F4f branchseq wrapper seq inner branches': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try\n    simp; first | match i with\n    | _ => apply?',
            'F4g branchseq wrapper plain inner': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try\n    match i with | _ => apply?',
            'F4h triple branchseq wrapper': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => simp; first | match i with | _ => try\n    apply?',
            'F4i branchseq wrapper bullet': 'theorem t : True := by\n  · simp; first | match g with | _ => simp; first | match h with | _ => try\n    apply?',
            'F4j branchseq wrapper branches-follow outer': 'theorem t : True := by\n  simp; first | match g with\n  | _ => simp; first | match h with | _ => try\n    apply?',
            'Z1 bare seg-branch 2nd': 'theorem t : True := by\n  first\n  | simp\n  | first | match g with | _ => apply?',
            'Z1b bare seg-branch 1st': 'theorem t : True := by\n  first\n  | first | match g with | _ => apply?',
            'Z1c bare seg-branch body next': 'theorem t : True := by\n  first\n  | simp\n  | first | match g with | _ =>\n    apply?',
            'Z4 case head seg-branch': 'theorem t : True := by\n  case h => first\n  | simp\n  | first | match g with | _ => apply?',
            'Z5 bullet head seg-branch': 'theorem t : True := by\n  · first\n  | simp\n  | first | match g with | _ => apply?',
            'Z6 bare seg-branch solve head': 'theorem t : True := by\n  solve\n  | first | match g with | _ => apply?',
            'L2a cases angle branch-carrying equal': 'theorem t : True := by\n  cases h <;> match g with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2b cases branch-carrying equal plain inner': 'theorem t : True := by\n  cases h with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2d induction branch-carrying equal': 'theorem t : True := by\n  induction h with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2e cases angle seq branch-carrying equal': 'theorem t : True := by\n  cases h <;> simp; match g with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2h cases branch-carrying body next': 'theorem t : True := by\n  cases h with\n  | _ => simp; first | match h with\n  | _ =>\n    apply?',
            'L2i cases two branch-carrying equal': 'theorem t : True := by\n  cases h with\n  | _ => simp; first | match g with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2k match branch-carrying equal (control)': 'theorem t : True := by\n  match g with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'L2n cases branch-carrying altcarried only equal': 'theorem t : True := by\n  cases h with\n  | _ => first | match h with\n  | _ => apply?',
            'L2s cases seq angle branch-carrying': 'theorem t : True := by\n  cases h with\n  | _ => simp <;> first | match h with\n  | _ => apply?',
            'F3i fun_induction bc equal': 'theorem t : True := by\n  fun_induction h with\n  | _ => simp; first | match h with\n  | _ => apply?',
            'F3m match bc second branch': 'theorem t : True := by\n  match g with\n  | a => simp\n  | _ => simp; first | match h with\n  | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text + "\n"), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            'X1 exact branch body': 'theorem t : True := by\n  first | match g with | _ => exact apply?',
            'X2 refine branch body': 'theorem t : True := by\n  first | match g with | _ => refine apply?',
            'X3 let body': 'theorem t : True := by\n  let x := apply?\n  simp',
            'X4 term match arm': 'theorem t : True := by\n  exact match g with | _ => apply?',
            'X5 seg exact body': 'theorem t : True := by\n  first\n  | first | match g with | _ => exact apply?',
            'X6 cases exact body': 'theorem t : True := by\n  cases h with\n  | _ => exact apply?',
            'X7 branchseq exact pending': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => exact apply?',
            'X8 refine term paren': 'theorem t : True := by\n  refine (match g with | _ => apply?)',
            'Y1 seg wrapper exact body': 'theorem t : True := by\n  first\n  | first | match g with | _ => exact apply?',
            'Y2 seg wrapper-pending exact inner': 'theorem t : True := by\n  first\n  | first | match g with | _ => try\n    exact apply?',
            'Y3 case head segpending exact': 'theorem t : True := by\n  case h => first\n  | first | match g with | _ => simp;\n    exact apply?',
            'Y4 case bc exact inner': 'theorem t : True := by\n  case h => match g with\n  | _ => simp; first | match h with\n  | _ => exact apply?',
            'Y5 branchseq wrapper exact': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try\n    exact apply?',
            'Y6 branchseq wrapper refine': 'theorem t : True := by\n  simp; first | match g with | _ => simp; first | match h with | _ => try\n    refine apply?',
            'Y7 seg pending let': 'theorem t : True := by\n  first\n  | first | match g with | _ => simp;\n    let x := apply?',
            'Y8 term match seg': 'theorem t : True := by\n  exact first | match g with | _ => apply?',
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text + "\n"), [])


if __name__ == "__main__":
    unittest.main()
