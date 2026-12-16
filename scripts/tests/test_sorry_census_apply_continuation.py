"""sorry_census must count a bare `apply?` continued from a tactic parent line.

`_apply_tactic_position` walks up to the line that opens the tactic block.
When that line already carries tactic text — `by trivial;`,
`by first | trivial |`, `by cases h with | intro =>` — the sequence,
alternative, or branch continues on the next line, so a bare `apply?`
there is in tactic position and can admit. The walk only accepted a
parent whose rest after `by` was empty or a lone tactic-body opener, so
every continued shape read as a term reference and slipped the census.

Term references stay exempt: `exact apply?`, a `;` inside a `let` term
(same line or continued), and `exact fun _ => apply?` elaborate no
admission and must not count.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def hits(text):
    return sorry_census.library_search_admit_tokens(
        text, sorry_census.strip_comments_map(text))


class ApplyContinuationTest(unittest.TestCase):
    def test_separator_continuations_count(self):
        for text in (
            "theorem t : True := by trivial;\n  apply?\n",
            "theorem t : True := by trivial <;>\n  apply?\n",
            "theorem t : True := by try trivial;\n  apply?\n",
            "theorem t : True := by (trivial;\n  apply?)\n",
            "theorem t : True := by\n  (trivial;\n   apply?)\n",
        ):
            with self.subTest(text=text):
                self.assertEqual([token for _, token in hits(text)], ["apply?"])

    def test_alternative_and_branch_continuations_count(self):
        for text in (
            "theorem t : True := by first | trivial |\n  apply?\n",
            "theorem t : True := by cases True.intro with | intro =>\n  apply?\n",
        ):
            with self.subTest(text=text):
                self.assertEqual([token for _, token in hits(text)], ["apply?"])

    def test_term_references_stay_exempt(self):
        for text in (
            "theorem t : True := by exact apply?\n",
            "theorem t : True := by exact (let x := True.intro; apply?)\n",
            "theorem t : True := by exact (let x := True.intro;\n  apply?)\n",
            "theorem t : True := by trivial; exact apply?\n",
            "theorem t : True := by exact fun _ => apply?\n",
        ):
            with self.subTest(text=text):
                self.assertEqual(hits(text), [])


if __name__ == "__main__":
    unittest.main()
