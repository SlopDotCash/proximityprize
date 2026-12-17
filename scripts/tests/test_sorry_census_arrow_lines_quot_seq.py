"""sorry_census must count a bare `apply?` behind a header whose
arrow sits on its own line, behind a binderless split `next`, and
inside a tactic quotation whose sequence continues on the next line.

A `case` header may split over three lines (`case h` / `x` / `=>
apply?`): the binder-only middle line and the arrow-alone line each
refused the walk, although the two-line split of the same header
already counted. A binderless `next` split before its arrow (`next`
/ `=> apply?`) refused the same way, in plain, segment, alternative,
branch-body, and quotation forms.

Inside a tactic quotation, a sequence pending on the opening line
(`(tactic| simp;` over `apply?)`, `(tactic| case h x => simp;`), a
plain tactic the sequence continues from on the next line, and an
alternative opener carrying pending segments (`(tactic| first` /
`| simp;` / `apply?)`) all refused, although the same-line quotation
forms and the `by`-block forms already counted.

Term references stay exempt throughout: an `exact`/`refine` or `let`
body behind these headers elaborates a term, an arrow line with no
header above it completes nothing, and an incomplete header with no
arrow below it stays refused.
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
    "arrow alone plain": T + "case h\n  x\n  => apply?",
    "arrow alone body next line": T + "case h\n  x\n  =>\n  apply?",
    "arrow alone seg": T + "first\n  | case h\n    x\n    => apply?",
    "arrow alone alt": T + "first | case h\n  x\n  => apply?",
    "arrow alone branch": T + "match g with | _ => case h\n  x\n  => apply?",
    "arrow alone quot": T + "exact `(tactic| case h\n   x\n   => apply?)",
    "arrow alone next": T + "next h\n  x\n  => apply?",
    "arrow alone colon binder": T + "case h\n  : P\n  => apply?",
    "arrow alone chained": T + "case h => case k\n  y\n  => apply?",
    "arrow alone two line": T + "case h\n  => apply?",
    "arrow alone two line seg": T + "first\n  | case h\n    => apply?",
    "binder paren three lines": T + "case h\n  : (fun x => x) = id\n  => apply?",
    "binder deep indent": T + "case h\n      x\n  => apply?",
    "binder seq body": T + "case h\n  x\n  => simp;\n  apply?",
    "binder alt body": T + "case h\n  x\n  => first | omega | apply?",
    "next binderless plain": T + "next\n  => apply?",
    "next binderless seg": T + "first\n  | next\n    => apply?",
    "next binderless alt": T + "first | next\n  => apply?",
    "next binderless branch": T + "match g with | _ => next\n  => apply?",
    "next binderless quot": T + "exact `(tactic| next\n   => apply?)",
    "next binderless body next line": T + "next\n  =>\n  apply?",
    "next binder colon three lines": T + "next\n  x : P\n  => apply?",
    "quot seq plain": T + "exact `(tactic| simp;\n   apply?)",
    "quot seq case": T + "exact `(tactic| case h x => simp;\n   apply?)",
    "quot seq seg": T + "exact `(tactic| first\n   | simp;\n     apply?)",
    "quot seq comb": T + "exact `(tactic| simp <;>\n   apply?)",
    "quot seq exact": T + "exact `(tactic| exact foo;\n   apply?)",
    "quot newline plain": T + "exact `(tactic| simp\n   apply?)",
    "quot newline case": T + "exact `(tactic| case h x => simp\n   apply?)",
    "quot wrapper": T + "exact `(tactic| try\n   apply?)",
    "quot alt seg": T + "exact `(tactic| first\n   | apply?)",
    "quot match opener": T + "exact `(tactic| match g with\n   | _ => apply?)",
}

EXEMPT = {
    "arrow alone exact": T + "case h\n  x\n  => exact apply?",
    "arrow alone let": T + "case h\n  x\n  => let y := 1; apply?",
    "arrow alone refine": T + "case h\n  x\n  => refine apply?",
    "arrow alone no header": T + "foo\n  x\n  => apply?",
    "arrow alone header incomplete": T + "case h\n  x\n  apply?",
    "arrow alone seg exact": T + "first\n  | case h\n    x\n    => exact apply?",
    "next binderless exact": T + "next\n  => exact apply?",
    "next binderless no arrow": T + "next\n  apply?",
    "next binder exact": T + "next\n  x\n  => exact apply?",
    "quot seq exact": T + "exact `(tactic| simp;\n   exact apply?)",
    "quot let": T + "exact `(tactic| let y := 1\n   apply?)",
    "quot alt no bar": T + "exact `(tactic| first | omega\n   apply?)",
    "quot exact term": T + "exact `(tactic| exact apply?)",
    "quot arrow alone exact": T + "exact `(tactic| case h\n   x\n   => exact apply?)",
}


class ArrowLinesQuotSeqTest(unittest.TestCase):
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
