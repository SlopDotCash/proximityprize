"""Text after the copyright close does not swallow the rest of the file."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)

HEADER = (
    "/-\n"
    "Copyright (c) 2026 X. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: Jean Dupont\n"
)


def errors_for(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return [(code, nr) for code, nr, _ in
            lint_style.regular_check(lines, Path("x.lean"))[0]]


class CopyrightCloseTrailingTests(unittest.TestCase):
    def test_close_with_trailing_comment_still_checks_docstring(self):
        self.assertEqual(errors_for(
            HEADER + "-/ -- end\n\nimport Foo\n\n"
            "theorem bar : True := trivial\n"),
            [(lint_style.ERR_MOD, 9)])

    def test_close_on_authors_line_still_checks_docstring(self):
        header = HEADER.replace("Authors: Jean Dupont\n",
                                "Authors: Jean Dupont -/\n")
        self.assertEqual(errors_for(
            header + "\nimport Foo\n\ntheorem bar : True := trivial\n"),
            [(lint_style.ERR_MOD, 8)])

    def test_close_with_trailing_text_and_docstring_passes(self):
        self.assertEqual(errors_for(
            HEADER + "-/ -- end\n\nimport Foo\n\n/-! Doc. -/\n"), [])
        self.assertEqual(errors_for(
            HEADER + "-/\n\nimport Foo\n\n/-! Doc. -/\n"), [])


if __name__ == "__main__":
    unittest.main()
