"""Adaptation-note spelling variants are flagged like the plain form."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(line):
    return lint_style.adaptation_note_check([(1, line)], "x.lean")[0]


class AdaptationNoteTests(unittest.TestCase):
    def test_spelling_variants_are_flagged(self):
        for line in ("-- Adaptation note: ported\n",
                     "-- ADAPTATION NOTE: ported\n",
                     "-- Adaptation  note: ported\n",
                     "-- adaptation\tnote: ported\n",
                     "-- adaptation-note: ported\n"):
            self.assertEqual(len(errors_for(line)), 1, line)

    def test_command_and_unrelated_lines_stay_quiet(self):
        self.assertEqual(errors_for("#adaptation_note ported\n"), [])
        self.assertEqual(errors_for("-- adaptation of the note\n"), [])
        self.assertEqual(errors_for("theorem foo : True := trivial\n"), [])


if __name__ == "__main__":
    unittest.main()
