"""The authors-line check reads tabs and a period before trailing space."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(authors):
    source = ("/-\nCopyright (c) 2026 X. All rights reserved.\n"
              "Released under Apache 2.0 license.\n"
              + authors + "-/\nimport Foo\n/-! Doc -/\n")
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.regular_check(lines, "x.lean")[0]


class AuthorsWhitespaceTests(unittest.TestCase):
    def test_whitespace_variants_are_flagged(self):
        for authors in ("Authors: Jean Dupont. \n",
                        "Authors: Jean\tDupont\n",
                        "Authors: Jean\tand\tMarie Curie\n",
                        "Authors: Jean  Dupont\n"):
            self.assertEqual(len(errors_for(authors)), 1, authors)

    def test_clean_authors_line_stays_quiet(self):
        self.assertEqual(errors_for("Authors: Jean Dupont, Marie Curie\n"), [])

    def test_plain_period_still_flagged(self):
        self.assertEqual(len(errors_for("Authors: Jean Dupont.\n")), 1)


if __name__ == "__main__":
    unittest.main()
