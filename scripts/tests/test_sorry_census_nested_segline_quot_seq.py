"""Nested segline openers, case-body-next-line pending lines, and
quotation sequences continuing after a closed inner quotation.

A branch segment whose body is itself an opener (`| _ => match h
with`, `| _ => first`) carries the nested branches below it: the
inner branch segment sequencing onward (`| _ => simp;` over
`apply?`), and an `apply?` on the inner branch line itself, are
in tactic position under an alternative, case, bullet, wrapper,
or quotation opener above the outer branch segment. A case
header whose body follows on the next line and then sequences
onward (`case h x =>` over `simp;` over `apply?`) puts the
`apply?` in tactic position inside quotations and branch
parents, and a branch parent whose branch body sequences onward
(`match g with | _ => simp`) continues on the following line
with or without a pending separator. Inside a quotation, a
plain tactic sequence continues after a closed inner quotation
(`exact `(tactic| simp)` over `apply?`) and after an
alternative chain sequencing onward (`first | simp`), exactly
as it does after a plain tactic.

A plain match opener above a branch-carrying nested opener
stays refused (the sibling nested-opener walk owns it), a
plain match branch whose body is an empty case header stays
refused (the sibling continuation walk counts it), an `apply?`
inside a term body on a nested branch line stays refused, and
`let` bodies stay refused.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census

T = "theorem t : True := by\n  "


def hits(src: str) -> int:
    return len(sorry_census.library_search_admit_tokens(src, [False] * len(src)))


COUNTED = {
    # quotation sequence continuing after a closed inner quotation
    "quot exact closed inner newline": T + "exact `(tactic| exact `(tactic| simp)\n   apply?)",
    "quot branch exact closed inner newline": T + "exact `(tactic| match g with | _ => exact `(tactic| simp)\n   apply?)",
    "quot seq exact closed inner newline": T + "exact `(tactic| omega; exact `(tactic| simp)\n   apply?)",
    "quot case exact closed inner newline": T + "exact `(tactic| case h x => exact `(tactic| simp)\n   apply?)",
    "quot exact branch-closed inner newline": T + "exact `(tactic| exact `(tactic| match h with | _ => simp)\n   apply?)",
    "quot wrapper exact closed inner": T + "exact `(tactic| try exact `(tactic| simp)\n   apply?)",
    "quot bullet exact closed inner": T + "exact `(tactic| · exact `(tactic| simp)\n   apply?)",
    "quot exact closed inner then pending": T + "exact `(tactic| exact `(tactic| simp)\n   simp;\n   apply?)",
    "quot refine closed inner newline": T + "exact `(tactic| refine `(tactic| simp)\n   apply?)",
    "quot exact double closed inner": T + "exact `(tactic| exact `(tactic| exact `(tactic| simp))\n   apply?)",
    "quot exact closed inner comb seq": T + "exact `(tactic| exact `(tactic| simp) <;> simp\n   apply?)",
    "quot paren plain newline": T + "exact `(tactic| (simp)\n   apply?)",
    "quot paren exact closed inner": T + "exact `(tactic| (exact `(tactic| simp))\n   apply?)",
    "quot paren seq newline": T + "exact `(tactic| (simp; omega)\n   apply?)",
    # branch segments carrying nested openers
    "quot segline nested pending": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => simp;\n       apply?))",
    "quot segline nested newline": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => simp\n       apply?))",
    "quot segline nested direct": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => apply?))",
    "quot segline nested alt-carried": T + "exact `(tactic| match g with\n   | _ => first | match h with\n     | _ => simp;\n       apply?))",
    "quot segline nested cases": T + "exact `(tactic| match g with\n   | _ => cases h with\n     | _ => simp;\n       apply?))",
    "quot segline nested induction": T + "exact `(tactic| match g with\n   | _ => induction h with\n     | _ => simp;\n       apply?))",
    "quot segline branch alt opener seg": T + "exact `(tactic| match g with\n   | _ => first\n     | simp;\n       apply?))",
    "quot segline branch alt opener direct": T + "exact `(tactic| match g with\n   | _ => first\n     | apply?))",
    "quot segline triple nested": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => match k with\n       | _ => simp;\n         apply?))",
    "quot segline nested comb": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => simp <;>\n       apply?))",
    "quot segline nested exact semi": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => exact foo;\n       apply?))",
    "quot segline nested wrapper": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => try simp;\n       apply?))",
    "quot segline nested bullet": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => · simp;\n       apply?))",
    "quot segline nested multi-branch": T + "exact `(tactic| match g with\n   | _ => match h with\n     | a => simp\n     | _ => omega;\n       apply?))",
    "quot segline branch wrapper opener": T + "exact `(tactic| match g with\n   | _ => try match h with\n     | _ => simp;\n       apply?))",
    "quot segline branch case opener": T + "exact `(tactic| match g with\n   | _ => case h x => match k with\n     | _ => simp;\n       apply?))",
    "quot segline branch bullet opener": T + "exact `(tactic| match g with\n   | _ => · match h with\n     | _ => simp;\n       apply?))",
    "quot segline branch seq opener": T + "exact `(tactic| match g with\n   | _ => omega; match h with\n     | _ => apply?))",
    "alt segline nested pending": T + "first | match g with\n  | _ => match h with\n    | _ => simp;\n      apply?",
    "alt segline nested direct": T + "first | match g with\n  | _ => match h with\n    | _ => apply?",
    "seg segline nested pending": T + "first\n  | match g with\n  | _ => match h with\n    | _ => simp;\n      apply?",
    "seg segline nested direct": T + "first\n  | match g with\n  | _ => match h with\n    | _ => apply?",
    "alt segline branch alt opener pending": T + "first | match g with\n  | _ => first\n    | simp;\n      apply?",
    "case-led segline nested": T + "case h x => first | match g with\n  | _ => match k with\n    | _ => simp;\n      apply?",
    "bullet segline nested": T + "· first | match g with\n  | _ => match h with\n    | _ => simp;\n      apply?",
    "wrapper segline nested": T + "try match g with\n  | _ => match h with\n    | _ => simp;\n      apply?",
    "case-led plain nested direct": T + "case h x => match g with\n  | _ => match k with\n    | _ => apply?",
    "bullet plain nested direct": T + "· match g with\n  | _ => match h with\n    | _ => apply?",
    "wrapper plain nested direct": T + "try match g with\n  | _ => match h with\n    | _ => apply?",
    # case body on the next line, then sequencing onward
    "quot branch case next-line pending": T + "exact `(tactic| match g with | _ => case h x =>\n   simp;\n     apply?))",
    "quot case next-line pending": T + "exact `(tactic| case h x =>\n   simp;\n     apply?))",
    "quot branch case next-line bullet": T + "exact `(tactic| match g with | _ => case h x =>\n   · simp;\n     apply?))",
    "quot segline case next-line pending": T + "exact `(tactic| match g with\n   | _ => case h x =>\n     simp;\n       apply?))",
    "quot alt case next-line pending": T + "exact `(tactic| first | case h x =>\n   simp;\n     apply?))",
    "quot branch case next-line exact": T + "exact `(tactic| match g with | _ => case h x =>\n   exact foo;\n     apply?))",
    "quot branch case next-line wrapper": T + "exact `(tactic| match g with | _ => case h x =>\n   try simp;\n     apply?))",
    "quot branch next next-line pending": T + "exact `(tactic| match g with | _ => next =>\n   simp;\n     apply?))",
    "quot branch case next-line alt": T + "exact `(tactic| match g with | _ => case h x =>\n   first | simp;\n     apply?))",
    "quot branch case next-line double": T + "exact `(tactic| match g with | _ => case h x =>\n   simp;\n   omega;\n     apply?))",
    "quot branch case next-line newline": T + "exact `(tactic| match g with | _ => case h x =>\n   omega\n     apply?))",
    "quot branch case next-line comb": T + "exact `(tactic| match g with | _ => case h x =>\n   simp <;>\n     apply?))",
    "quot branch case next-line nested case": T + "exact `(tactic| match g with | _ => case h x =>\n   case k y => simp;\n     apply?))",
    "quot double case next-line": T + "exact `(tactic| case h x => case k y =>\n   simp;\n     apply?))",
    "alt branch case next-line pending": T + "first | match g with | _ => case h x =>\n    simp;\n    apply?",
    "alt branch case next-line direct": T + "first | match g with | _ => case h x =>\n    apply?",
    "by case next-line deeper apply": T + "case h x =>\n    simp;\n      apply?",
    "quot seg case next-line pending": T + "exact `(tactic| first\n   | case h x =>\n     simp;\n       apply?))",
    # branch parents sequencing onward without a separator
    "alt branch body pending line": T + "first | match g with | _ => simp\n    omega;\n    apply?",
    "plain branch body pending line": T + "match g with | _ => simp\n    omega;\n    apply?",
    "alt branch body direct": T + "first | match g with | _ => simp\n    apply?",
    "plain branch body direct": T + "match g with | _ => simp\n    apply?",
    "quot branch body pending line": T + "exact `(tactic| match g with | _ => simp\n   omega;\n     apply?))",
    # plain segments sequencing onward without a separator
    "quot alt seg plain newline": T + "exact `(tactic| first\n   | simp\n     apply?))",
    # compositions
    "quot nested segline case next-line": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => case k y =>\n       simp;\n         apply?))",
    "quot nested segline closed inner": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => exact `(tactic| simp)\n       apply?))",
    "quot case next-line nested segline": T + "exact `(tactic| case h x =>\n   match g with\n     | _ => match k with\n       | _ => simp;\n         apply?))",
}

EXEMPT = {
    "plain nested direct": T + "match g with\n  | _ => match h with\n    | _ => apply?",
    "plain nested pending": T + "match g with\n  | _ => match h with\n    | _ => simp;\n      apply?",
    "plain nested alt seg": T + "match g with\n  | _ => first\n    | apply?",
    "plain match branch case next-line": T + "match g with | _ => case h x =>\n    simp;\n    apply?",
    "plain segline branch pending": T + "match g with\n  | _ => simp;\n    apply?",
    "quot nested exact term branch": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => exact (fun x => apply?)))",
    "alt nested exact term branch": T + "first | match g with\n  | _ => match h with\n    | _ => exact (fun x => apply?)",
    "quot nested fun term branch": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => (fun x => apply?)))",
    "quot nested let branch": T + "exact `(tactic| match g with\n   | _ => match h with\n     | _ => let y := 1\n       apply?))",
    "quot case next-line let": T + "exact `(tactic| case h x =>\n   let y := 1\n     apply?)",
    "quot branch case next-line let": T + "exact `(tactic| match g with | _ => case h x =>\n   let y := 1;\n     apply?))",
    "alt nested refine term": T + "first | match g with\n  | _ => match h with\n    | _ => refine apply?",
    "term match segline nested": T + "first | match g with\n  | _ => exact (match h with | _ => apply?)",
    "by exact newline": T + "exact foo\n    apply?",
    "by simp deeper newline": T + "simp\n      apply?",
    "quot alt exact segment newline": T + "exact `(tactic| first | exact `(tactic| simp)\n   apply?)",
    "quot seg exact segment newline": T + "exact `(tactic| first\n   | exact `(tactic| simp)\n     apply?))",
    "quot seq let part": T + "exact `(tactic| simp; let y := 1\n   apply?)",
    "quot alt onward newline": T + "exact `(tactic| first | simp\n   apply?)",
    "quot branch alt onward newline": T + "exact `(tactic| match g with | _ => first | simp\n   apply?)",
}


class NestedSeglineQuotSeqTests(unittest.TestCase):
    def test_counted_shapes(self) -> None:
        for name, src in COUNTED.items():
            with self.subTest(name=name):
                self.assertEqual(hits(src), 1, name)

    def test_exempt_shapes(self) -> None:
        for name, src in EXEMPT.items():
            with self.subTest(name=name):
                self.assertEqual(hits(src), 0, name)


if __name__ == "__main__":
    unittest.main()
