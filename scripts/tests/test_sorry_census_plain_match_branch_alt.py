"""sorry_census must count a bare `apply?` under a plain match branch alternative.

`_apply_tactic_position` walks up from an `apply?` to the line that opens
its tactic block. When a plain (non-sequenced) match-family opener has a
branch body opening a `first`/`solve` alternative —
`match g with | _ => first | apply?`, the same with the alternative lines
or the branch body on the following lines — the bare `apply?` in that
alternative is in tactic position and can admit. `_tactic_prefix` accepts
only a match opener ending at a branch `=>` or a line opening with the
alternative head, and the parent walk accepts only a lone opener or plain
branch parents, so every plain match branch alternative read as a term
reference and slipped the census.

Term references stay exempt: an opener after `exact`, a branch body
opening with `exact`/`refine`, a term match inside parentheses (including
across lines), a `let`-term sequence, and `exact apply?` elaborate no
admission and must not count. The parent walk discharges a crossed plain
branch alternative only at the tactic start that opened the block, so a
term match nested under a tactic branch stays exempt too.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text: str) -> list[str]:
    return [tactic for _, tactic in
            sorry_census.library_search_admit_tokens(text, [False] * len(text))]


class PlainMatchBranchAltTest(unittest.TestCase):
    def test_plain_match_branch_alternatives_count(self) -> None:
        shapes = {
            "match branch first": "theorem t : True := by match g with | _ => first | apply?",
            "match branch solve": "theorem t : True := by match g with | _ => solve | apply?",
            "cases branch first": "theorem t : True := by cases g with | _ => first | apply?",
            "induction branch first": "theorem t : True := by induction g with | _ => first | apply?",
            "fun_induction branch first": "theorem t : True := by fun_induction g with | _ => first | apply?",
            "match second branch first": "theorem t : True := by match g with | a => simp | _ => first | apply?",
            "match branch try first": "theorem t : True := by match g with | _ => try first | apply?",
            "match branch second alternative": "theorem t : True := by match g with | _ => first | simp | apply?",
            "match branch nested first": "theorem t : True := by match g with | _ => first | first | apply?",
            "match branch alt match alt": "theorem t : True := by match g with | _ => first | match h with | _ => first | apply?",
            "match branch set_option first": "theorem t : True := by match g with | _ => set_option foo true in first | apply?",
            "set_option match branch first": "theorem t : True := by set_option foo true in match g with | _ => first | apply?",
            "match scrutinee brackets branch first": "theorem t : True := by match g [x] with | _ => first | apply?",
            "match pattern arguments branch first": "theorem t : True := by match g with | .some x => first | apply?",
            "match branch first parenthesized": "theorem t : True := by (match g with | _ => first | apply?)",
            "match branch first bulleted": "theorem t : True := by\n  \u00b7 match g with | _ => first | apply?",
            "match branch first show_term": "theorem t : True := by show_term match g with | _ => first | apply?",
            "match branch first all_goals": "theorem t : True := by all_goals match g with | _ => first | apply?",
            "match branch first repeat": "theorem t : True := by repeat match g with | _ => first | apply?",
            "match branch first tactic quotation": "theorem t : True := by exact `(tactic| match g with | _ => first | apply?)",
            "match branch first alternative lines": "theorem t : True := by\n  match g with | _ => first\n  | apply?",
            "match branch first second alternative lines": "theorem t : True := by\n  match g with | _ => first\n  | simp\n  | apply?",
            "by line match branch first alternative line": "theorem t : True := by match g with | _ => first\n  | apply?",
            "match branch first alternative body line": "theorem t : True := by\n  match g with | _ => first\n    | apply?",
            "match opener branch first alternative line": "theorem t : True := by\n  match g with\n  | _ => first\n  | apply?",
            "match opener second branch first alternative line": "theorem t : True := by\n  match g with\n  | a => simp\n  | _ => first\n  | apply?",
            "by opener branch first alternative line": "theorem t : True := by match g with\n  | _ => first\n  | apply?",
            "match branch body next line first": "theorem t : True := by\n  match g with | _ =>\n    first | apply?",
            "match branch body next line first match": "theorem t : True := by\n  match g with | _ =>\n    first | match h with | _ => apply?",
            "match branch body next line nested first": "theorem t : True := by\n  match g with | _ =>\n    first | first | apply?",
            "by match branch body next line": "theorem t : True := by match g with | _ =>\n  first | apply?",
            "by line match branch first same line": "theorem t : True := by\n  match g with | _ => first | apply?",
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), ["apply?"])

    def test_term_references_stay_exempt(self) -> None:
        shapes = {
            "exact match branch first": "theorem t : True := by exact match g with | _ => first | apply?",
            "match branch exact first": "theorem t : True := by match g with | _ => exact first | apply?",
            "match branch refine first": "theorem t : True := by match g with | _ => refine first | apply?",
            "exact parenthesized match branch first": "theorem t : True := by exact (match g with | _ => first | apply?)",
            "exact apply term": "theorem t : True := by exact apply?",
            "let term sequence": "theorem t : True := by exact (let x := 1; apply?)",
            "term parenthesis alternative line": "theorem t : True := by exact (\n  match g with | _ => first\n  | apply?)",
            "term parenthesis same line": "theorem t : True := by exact (\n  match g with | _ => first | apply?)",
            "exact branch term match alternative line": "theorem t : True := by match g with | _ => exact\n  match h with | _ => first\n  | apply?",
            "exact parenthesis in alternative": "theorem t : True := by match g with | _ => first\n  | exact (match h with | _ => first | apply?)",
            "term parenthesis opener branch first": "theorem t : True := by exact (\n  match g with\n  | _ => first\n  | apply?)",
            "term parenthesis body next line": "theorem t : True := by exact (\n  match g with | _ =>\n    first | apply?)",
        }
        for name, text in shapes.items():
            with self.subTest(shape=name):
                self.assertEqual(hits(text + "\n"), [])


if __name__ == "__main__":
    unittest.main()
