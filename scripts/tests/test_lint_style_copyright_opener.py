"""Copyright opener spellings still start the header."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)

BODY = ("Copyright (c) 2026 X. All rights reserved.\n"
        "Released under Apache 2.0 license.\n"
        "Authors: Jean Dupont\n-/\nimport Foo\n/-! Doc -/\n")


def errors_for(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.regular_check(lines, "x.lean")[0]


class CopyrightOpenerTests(unittest.TestCase):
    def test_opener_variants_start_the_header(self):
        for source in ("/-\n" + BODY, "/-  \n" + BODY,
                       "/- Copyright (c) 2026 X. All rights reserved.\n"
                       + BODY.split("\n", 1)[1],
                       "\ufeff/-\n" + BODY):
            self.assertEqual(errors_for(source), [], repr(source[:30]))

    def test_missing_module_docstring_still_reported(self):
        source = ("/- Copyright (c) 2026 X. All rights reserved.\n"
                  "Released under Apache 2.0 license.\n"
                  "Authors: Jean Dupont\n-/\nimport Foo\n"
                  "theorem foo : True := trivial\n")
        self.assertEqual([code for code, _, _ in errors_for(source)],
                         [lint_style.ERR_MOD])

    def test_missing_header_still_reported(self):
        errors = errors_for("import Foo\n/-! Doc -/\n")
        self.assertIn(lint_style.ERR_COP, [code for code, _, _ in errors])


if __name__ == "__main__":
    unittest.main()
