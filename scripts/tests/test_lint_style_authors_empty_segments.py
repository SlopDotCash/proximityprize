"""Empty author segments are a malformed authors list."""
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
              + authors + "\n-/\nimport Foo\n/-! Doc -/\n")
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.regular_check(lines, "x.lean")[0]


class AuthorsEmptySegmentTests(unittest.TestCase):
    def test_empty_segments_are_reported(self):
        for authors in ("Authors: Jean Dupont,", "Authors: Jean,, Marie",
                        "Authors: ", "Authors: , Jean",
                        "Authors: Jean, ", "Authors: ,"):
            self.assertEqual(
                [code for code, _, _ in errors_for(authors)],
                [lint_style.ERR_AUT], authors)

    def test_named_authors_stay_quiet(self):
        for authors in ("Authors: Jean Dupont",
                        "Authors: Jean Dupont, Marie Curie"):
            self.assertEqual(errors_for(authors), [], authors)


if __name__ == "__main__":
    unittest.main()
