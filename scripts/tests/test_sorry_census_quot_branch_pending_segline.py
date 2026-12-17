"""sorry_census must count a bare `apply?` continuing a quotation
branch body, a quotation carried by an alternative segment, and a
branch segment whose body sequences onward under a structured opener.

Inside a tactic quotation, a match branch body sequencing onward
(`(tactic| match g with | _ => simp;` over `apply?)`, the newline,
`<;>`, wrapper, `exact foo;`, alternative-chain, and bullet forms)
refused the walk, although the plain quotation sequence and the
`by`-block branch forms already counted. A quotation carried by an
alternative segment (`| exact `(tactic| simp;`) refused the same
way, and a branch segment whose body sequences onward
(`| _ => simp;` under an alt-carried, case-led, bullet-led, or
quotation opener) never parented the line below it.

A plain match opener above a branch-pending segment stays refused:
that continuation shape belongs to the sibling continuation walk,
exactly as the plain pending segment does. Term bodies stay
exempt throughout: `exact`/`refine` and `let` bodies behind these
branches remain uncounted.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census  # noqa: E402


def admit_count(text: str) -> int:
    return len([
        token for _pos, token in sorry_census.library_search_admit_tokens(
            text, [False] * len(text))])


T = "theorem t : True := by\n  "

COUNTED = {
    "quot match semi": T + "exact `(tactic| match g with | _ => simp;\n   apply?)",
    "quot match newline": T + "exact `(tactic| match g with | _ => simp\n   apply?)",
    "quot match comb": T + "exact `(tactic| match g with | _ => simp <;>\n   apply?)",
    "quot match wrapper": T + "exact `(tactic| match g with | _ => try\n   apply?)",
    "quot match exact pending": T + "exact `(tactic| match g with | _ => exact foo;\n   apply?)",
    "quot match alt pending": T + "exact `(tactic| match g with | _ => first | simp;\n   apply?)",
    "quot match bullet": T + "exact `(tactic| match g with | _ => ·\n   apply?)",
    "quot cases pending": T + "exact `(tactic| cases g with | inl x => simp;\n   apply?)",
    "quot alt match semi": T + "exact `(tactic| first | match g with | _ => simp;\n   apply?)",
    "quot seq match pending": T + "exact `(tactic| omega; match g with | _ => simp;\n   apply?)",
    "quot multi branch pending": T + "exact `(tactic| match g with | a => simp | _ => omega;\n   apply?)",
    "quot branch alt opener": T + "exact `(tactic| match g with | _ => first\n   | apply?)",
    "seg quot semi": T + "first\n  | exact `(tactic| simp;\n      apply?)",
    "seg quot newline": T + "first\n  | exact `(tactic| simp\n      apply?)",
    "seg case quot semi": T + "first\n  | case h x => exact `(tactic| simp;\n      apply?)",
    "seg branch quot semi": T + "first\n  | match g with | _ => exact `(tactic| simp;\n      apply?)",
    "branch seg quot": T + "match g with\n  | _ => exact `(tactic| simp;\n      apply?)",
    "seg quot case empty": T + "first\n  | exact `(tactic| case h x =>\n      apply?)",
    "seg quot match segline": T + "first\n  | exact `(tactic| match g with\n      | _ => simp;\n        apply?)",
    "alt segline pending": T + "first | match g with\n  | _ => simp;\n    apply?",
    "alt segline newline": T + "first | match g with\n  | _ => simp\n    apply?",
    "alt segline wrapper": T + "first | match g with\n  | _ => try\n    apply?",
    "alt segline comb": T + "first | match g with\n  | _ => simp <;>\n    apply?",
    "alt segline bullet": T + "first | match g with\n  | _ => ·\n    apply?",
    "case segline pending": T + "case h => match g with\n  | _ => simp;\n    apply?",
    "bullet segline pending": T + "· match g with\n  | _ => simp;\n    apply?",
    "alt head seg pending": T + "first\n  | match g with\n  | _ => simp;\n    apply?",
    "quot segline plain pending": T + "exact `(tactic| match g with\n   | _ => simp;\n     apply?)",
    "quot segline alt pending": T + "exact `(tactic| first | match g with\n   | _ => simp;\n     apply?)",
    "quot segline case pending": T + "exact `(tactic| case h => match g with\n   | _ => simp;\n     apply?)",
    "quot case empty plain": T + "exact `(tactic| case h x =>\n   apply?)",
    "quot next empty plain": T + "exact `(tactic| next =>\n   apply?)",
    "quot bullet case": T + "exact `(tactic| case h x =>\n   ·\n   apply?)",
    "quot bullet seg": T + "exact `(tactic| first\n   | ·\n     apply?)",
    "seg bullet": T + "first\n  | ·\n    apply?",
    "seg bullet pending": T + "first\n  | · simp;\n    apply?",
}

EXEMPT = {
    "quot match exact": T + "exact `(tactic| match g with | _ => simp;\n   exact apply?)",
    "quot match let": T + "exact `(tactic| match g with | _ => let y := 1\n   apply?)",
    "quot branch let pending": T + "exact `(tactic| match g with | _ => let y := 1;\n   apply?)",
    "seg quot exact": T + "first\n  | exact `(tactic| simp;\n      exact apply?)",
    "seg quot let": T + "first\n  | exact `(tactic| let y := 1\n      apply?)",
    "quot bullet exact": T + "exact `(tactic| case h x =>\n   ·\n   exact apply?)",
    "quot case empty exact": T + "exact `(tactic| case h x =>\n   exact apply?)",
    "segline let": T + "first | match g with\n  | _ => let y := 1\n    apply?",
    "segline exact term": T + "first | match g with\n  | _ => exact (fun x => apply?)",
    "segline refine term": T + "first | match g with\n  | _ => refine apply?",
    "seg bullet exact": T + "first\n  | ·\n    exact apply?",
    "plain segline pending": T + "match g with\n  | _ => simp;\n    apply?",
    "plain segline wrapper": T + "match g with\n  | _ => try\n    apply?",
    "plain segline bullet": T + "match g with\n  | _ => ·\n    apply?",
    "plain segline newline": T + "match g with\n  | _ => simp\n    apply?",
}


class QuotBranchPendingSeglineTest(unittest.TestCase):
    def test_counted(self):
        for name, text in COUNTED.items():
            with self.subTest(name=name):
                self.assertEqual(admit_count(text), 1, name)

    def test_exempt(self):
        for name, text in EXEMPT.items():
            with self.subTest(name=name):
                self.assertEqual(admit_count(text), 0, name)


if __name__ == "__main__":
    unittest.main()
