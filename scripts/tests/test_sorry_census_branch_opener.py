"""sorry_census must count a bare `apply?` under a branch-carried opener.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When a branch or alternative line carries the nested
opener itself — `| _ => match g with`, `| _ => first`, `| match g with` —
the inner branches sit on the following lines, so a bare `apply?` there
is in tactic position and can admit. The walk only accepted a parent
line that was a lone opener, a `| ... =>` branch line, or a tactic-body
opener, so every branch-carried shape read as a term reference and
slipped the census.

Term references stay exempt: a nested term `match` under `exact` or in a
`def` body elaborates no admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class BranchOpenerTest(unittest.TestCase):
    def test_branch_carried_openers_count(self) -> None:
        shapes = {
            "nested match": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => match g with\n"
                "         | _ => apply?\n"
            ),
            "nested first": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => first\n"
                "         | apply?\n"
            ),
            "nested solve": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => solve\n"
                "         | apply?\n"
            ),
            "nested cases": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => cases g with\n"
                "         | _ => apply?\n"
            ),
            "nested induction": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => induction g with\n"
                "         | _ => apply?\n"
            ),
            "nested fun_induction": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => fun_induction g with\n"
                "         | _ => apply?\n"
            ),
            "set_option in nested match": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => set_option foo true in match g with\n"
                "         | _ => apply?\n"
            ),
            "wrapper before nested match": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => try match g with\n"
                "             | _ => apply?\n"
            ),
            "outer match on by line": (
                "theorem t : True := by match h with\n"
                "  | _ => match g with\n"
                "         | _ => apply?\n"
            ),
            "double nested match": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => match g with\n"
                "         | _ => match k with\n"
                "                | _ => apply?\n"
            ),
            "inner branch body on next line": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => match g with\n"
                "         | _ =>\n"
                "           apply?\n"
            ),
            "cases branch carries match": (
                "theorem t : True := by\n"
                "  cases h with\n"
                "  | _ => match g with\n"
                "         | _ => apply?\n"
            ),
            "case line carries match": (
                "theorem t : True := by\n"
                "  case _ => match g with\n"
                "            | _ => apply?\n"
            ),
            "first alternative carries match": (
                "theorem t : True := by\n"
                "  first\n"
                "    | match g with\n"
                "      | _ => apply?\n"
            ),
            "first alternative carries first": (
                "theorem t : True := by\n"
                "  first\n"
                "    | first\n"
                "      | apply?\n"
            ),
            "solve alternative carries match": (
                "theorem t : True := by\n"
                "  solve\n"
                "    | match g with\n"
                "      | _ => apply?\n"
            ),
            "first alternative carries cases": (
                "theorem t : True := by\n"
                "  first\n"
                "    | cases g with\n"
                "      | _ => apply?\n"
            ),
            "branch first alternative carries match": (
                "theorem t : True := by\n"
                "  match h with\n"
                "  | _ => first\n"
                "         | match g with\n"
                "           | _ => apply?\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "exact term match nested": (
                "theorem t : True := by\n"
                "  exact match h with\n"
                "  | _ => match g with\n"
                "         | _ => apply?\n"
            ),
            "exact parenthesized term match nested": (
                "theorem t : True := by\n"
                "  exact (match h with\n"
                "    | _ => match g with\n"
                "      | _ => apply?)\n"
            ),
            "def term match nested": (
                "def f : Nat := match h with\n"
                "  | _ => match g with\n"
                "         | _ => apply?\n"
            ),
            "exact apply?": "theorem t : True := by\n  exact apply?\n",
            "exact term match": (
                "theorem t : True := by\n"
                "  exact match h with\n"
                "  | _ => apply?\n"
            ),
        }
        for name, text in shapes.items():
            with self.subTest(name=name):
                self.assertEqual(hits(text), [])


if __name__ == "__main__":
    unittest.main()
