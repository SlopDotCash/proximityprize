"""sorry_census must count a bare `apply?` under a sequenced opener.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When that opener follows tactic text on the same line —
`simp; match g with`, `simp <;> first`, `try match g with`, or a branch
line carrying one after a sequence, `| _ => simp; match h with` — the
branches still sit on the following lines, so a bare `apply?` there is in
tactic position and can admit. The walk only accepted a parent line that
was a lone opener, so every sequenced shape read as a term reference and
slipped the census.

Term references stay exempt: a `match` after `exact` (with or without a
preceding sequence), a `;` inside a `let` term, and a `def` match
elaborate no admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class SequencedOpenerTest(unittest.TestCase):
    def test_sequenced_openers_count(self) -> None:
        shapes = {
            "semicolon match": (
                "theorem t : True := by\n"
                "  simp; match g with\n"
                "  | _ => apply?\n"
            ),
            "semicolon match body next line": (
                "theorem t : True := by\n"
                "  simp; match g with\n"
                "  | _ =>\n"
                "    apply?\n"
            ),
            "sequenced match second branch": (
                "theorem t : True := by\n"
                "  simp; match g with\n"
                "  | _ => trivial\n"
                "  | _ => apply?\n"
            ),
            "seq combinator match": (
                "theorem t : True := by\n"
                "  simp <;> match g with\n"
                "  | _ => apply?\n"
            ),
            "semicolon cases": (
                "theorem t : True := by\n"
                "  simp; cases g with\n"
                "  | _ => apply?\n"
            ),
            "semicolon induction": (
                "theorem t : True := by\n"
                "  simp; induction g with\n"
                "  | _ => apply?\n"
            ),
            "semicolon first": (
                "theorem t : True := by\n"
                "  simp; first\n"
                "  | apply?\n"
            ),
            "semicolon solve": (
                "theorem t : True := by\n"
                "  simp; solve\n"
                "  | apply?\n"
            ),
            "opener on by line": (
                "theorem t : True := by simp; match g with\n"
                "  | _ => apply?\n"
            ),
            "bullet sequenced match": (
                "theorem t : True := by\n"
                "  · simp; match g with\n"
                "    | _ => apply?\n"
            ),
            "parenthesized sequence": (
                "theorem t : True := by\n"
                "  (simp; match g with\n"
                "  | _ => apply?)\n"
            ),
            "wrapper sequenced match": (
                "theorem t : True := by\n"
                "  try simp; match g with\n"
                "  | _ => apply?\n"
            ),
            "wrapper opener": (
                "theorem t : True := by\n"
                "  try match g with\n"
                "  | _ => apply?\n"
            ),
            "all_goals opener": (
                "theorem t : True := by\n"
                "  all_goals match g with\n"
                "  | _ => apply?\n"
            ),
            "inline branch after sequence": (
                "theorem t : True := by\n"
                "  simp; match g with | _ => apply?\n"
            ),
            "inline first after sequence": (
                "theorem t : True := by\n"
                "  simp; first | apply?\n"
            ),
            "branch carries sequenced match": (
                "theorem t : True := by\n"
                "  match g with\n"
                "  | _ => simp; match h with\n"
                "    | _ => apply?\n"
            ),
            "alternative carries sequenced match": (
                "theorem t : True := by\n"
                "  first\n"
                "  | simp; match g with\n"
                "    | _ => apply?\n"
            ),
            "deeper nested match": (
                "theorem t : True := by\n"
                "  simp; match g with\n"
                "  | _ =>\n"
                "    match h with\n"
                "    | _ => apply?\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "exact match": (
                "theorem t : True := by exact match g with\n"
                "  | _ => apply?\n"
            ),
            "exact match after sequence": (
                "theorem t : True := by\n"
                "  simp; exact match g with\n"
                "  | _ => apply?\n"
            ),
            "parenthesized term sequence": (
                "theorem t : True := by\n"
                "  exact (simp; match g with\n"
                "  | _ => apply?)\n"
            ),
            "let term sequence": (
                "theorem t : True := by exact (let x := y; match g with\n"
                "  | _ => apply?)\n"
            ),
            "def match": (
                "def x : Nat := match g with\n"
                "  | _ => apply?\n"
            ),
            "exact apply after sequence": (
                "theorem t : True := by\n"
                "  simp; exact apply?\n"
            ),
            "exact parenthesized inline match": (
                "theorem t : True := by\n"
                "  exact (match g with | _ => apply?)\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == "__main__":
    unittest.main()
