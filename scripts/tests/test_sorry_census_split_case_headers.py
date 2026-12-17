"""sorry_census must count a bare `apply?` behind a `case` header
split across lines, and behind a depth-0 binder arrow.

Lean whitespace lets a `case` header break across lines: the header
line ends before its arrow (`case h`) and the next line completes
it (`x => apply?`). The census walk treated the continuation line
as an unknown prefix and refused every such shape: plain, segment
(`| case h`), alternative (`first | case h`), and branch-body
(`| _ => case h`) forms, in tactic blocks and quotations alike,
although the one-line forms of the same headers already counted.
The walk now rejoins a continuation line to its header line and
applies the same checks the one-line form passes; an incomplete
header with no completion below it stays refused, as does a
continuation with no header above it.

A binder carrying its own depth-0 arrow (`case h : fun x => x =>`)
keeps the header open past that arrow, exactly as the
parenthesized binder already did; the alternative walk cut at the
binder arrow and refused the rest. A `let` body behind a header
(`case h => let f := fun x => apply?`) stays exempt: it is a term
body, not a branch pattern.

Term references stay exempt throughout: an `exact`/`refine` or
`let` body behind a split header elaborates a term.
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
    "plain": T + "case h\n  x => apply?",
    "plain deep": T + "case h\n    x => apply?",
    "plain colon split": T + "case h :\n  x = 1 => apply?",
    "plain binder split": T + "case h : (fun x\n  => x) = id => apply?",
    "plain binder two lines": T + "case h : (fun x\n  => x) =\n  id => apply?",
    "plain chained split": T + "case h => case k\n  x => apply?",
    "plain body next line": T + "case h\n  x =>\n  apply?",
    "plain seq body": T + "case h\n  x => simp;\n  apply?",
    "plain seq body dedent": T + "case h\n    x => simp;\n  apply?",
    "plain simp then apply below": T + "case h\n  x => simp\n  apply?",
    "plain alt body": T + "case h\n  x => first | omega | apply?",
    "plain match body": T + "case h\n  x => match g with | _ => apply?",
    "plain bullet body": T + "case h\n  x => · apply?",
    "plain alt head below": T + "case h\n  x => first\n  | apply?",
    "plain two binders": T + "case h x\n  y => apply?",
    "plain seq before": T + "simp; case h\n  x => apply?",
    "plain wrapper": T + "try case h\n  x => apply?",
    "seg": T + "first\n  | case h\n    x => apply?",
    "seg body next line": T + "first\n  | case h\n    x =>\n    apply?",
    "seg seq body": T + "first\n  | case h\n    x => simp;\n    apply?",
    "seg alt body": T + "first\n  | case h\n    x => first\n    | apply?",
    "seg wrapper": T + "first\n  | try case h\n    x => apply?",
    "alt": T + "first | case h\n  x => apply?",
    "alt seq body": T + "first | case h\n  x => simp;\n  apply?",
    "alt body next line": T + "first | case h\n  x =>\n  apply?",
    "alt match body": T + "first | case h\n  x => match g with | _ => apply?",
    "solve alt": T + "solve | case h\n  x => apply?",
    "branch": T + "match g with | _ => case h\n  x => apply?",
    "branch multiline": T + "match g with\n  | _ => case h\n    x => apply?",
    "branch body next line": T + "match g with | _ => case h\n  x =>\n  apply?",
    "branch alt body": T + "match g with | _ => case h\n  x => first | omega | apply?",
    "seg branch": T + "first\n  | match g with | _ => case h\n    x => apply?",
    "quot": T + "exact `(tactic| case h\n   x => apply?)",
    "quot seg": T + "exact `(tactic| first\n   | case h\n     x => apply?)",
    "depth0 alt fun": T + "first | case h : fun x => x => apply?",
    "depth0 alt fun nested": T + "first | case h : fun x => fun y => x => apply?",
    "depth0 seg fun": T + "first\n  | case h : fun x => x => apply?",
    "depth0 plain fun": T + "case h : fun x => x => apply?",
    "case alt head below": T + "case h => first\n  | apply?",
    "seq case same line": T + "simp; case h => apply?",
}

EXEMPT = {
    "plain exact": T + "case h\n  x => exact apply?",
    "seg exact": T + "first\n  | case h\n    x => exact apply?",
    "alt exact": T + "first | case h\n  x => exact apply?",
    "plain refine": T + "case h\n  x => refine apply?",
    "plain let": T + "case h\n  x => let y := 1; apply?",
    "plain match exact": T + "case h\n  x => match g with | _ => exact apply?",
    "alt match exact": T + "first | case h\n  x => match g with | _ => exact apply?",
    "header then term line": T + "case h\n  x =>\n  exact apply?",
    "no case above": T + "foo\n  x => apply?",
    "seg no case above": T + "first\n  | foo\n    x => apply?",
    "case no arrow after": T + "case h\n  x apply?",
    "header no completion": T + "case h\n  apply?",
    "seg header no completion": T + "first\n  | case h\n    apply?",
    "alt header no completion": T + "first | case h\n  apply?",
    "foo completion": T + "foo\n  x =>\n  apply?",
    "foo completion seq": T + "foo\n  x => simp;\n  apply?",
    "depth0 exact": T + "first | case h : fun x => exact apply?",
    "let fun body": T + "case h => let f := fun x => apply?",
    "alt let fun body": T + "first | case h => let f := fun x => apply?",
    "term fun": T + "exact (fun x => apply?)",
}


class SplitCaseHeadersTest(unittest.TestCase):
    def test_counted(self) -> None:
        for name, text in COUNTED.items():
            with self.subTest(name=name):
                self.assertEqual(admit_count(text), 1)

    def test_exempt(self) -> None:
        for name, text in EXEMPT.items():
            with self.subTest(name=name):
                self.assertEqual(admit_count(text), 0)


if __name__ == "__main__":
    unittest.main()
