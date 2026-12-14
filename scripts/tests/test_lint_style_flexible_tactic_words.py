"""Flexible-tactic names inside identifiers do not excuse a bare simp."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(next_line):
    lines = [(1, "  simp\n"), (2, next_line)]
    return lint_style.nonterminal_simp_check(lines, "x.lean")[0]


class FlexibleTacticWordTests(unittest.TestCase):
    def test_identifier_containing_tactic_name_still_flags(self):
        for next_line in ("  exact string_lemma\n",
                          "  exact label_foo\n",
                          "  omega_lemma\n"):
            self.assertEqual(len(errors_for(next_line)), 1, next_line)

    def test_standalone_flexible_tactic_still_excuses(self):
        for next_line in ("  ring\n", "  omega\n", "  aesop\n"):
            self.assertEqual(errors_for(next_line), [], next_line)

    def test_plain_next_tactic_still_flags(self):
        self.assertEqual(len(errors_for("  exact foo\n")), 1)


if __name__ == "__main__":
    unittest.main()
