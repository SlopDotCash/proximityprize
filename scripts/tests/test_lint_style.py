"""String tracking in lint-style must count non-escaped quotes as a whole.

`annotate_strings` decides whether a line starts or ends a string literal by
the parity of its non-escaped quotes. `%` binds tighter than `-`, so the
unparenthesised form counted `total - (escaped % 2)` instead of
`(total - escaped) % 2`: a line with three (or five, ...) unescaped quotes
never toggled the string state, and every later line was classified the wrong
way round until the next odd-quote line. A forbidden `set_option` after such a
line escaped the gate, and `set_option` text inside a multi-line string was
flagged instead.

Counting `\"` substrings was still wrong: a quote after an even run of
backslashes (`"a\\"`) is unescaped, not escaped, so the substring count
undercounted by one and the same bypass survived for lines like
`"a\\" ++ "b`. Quotes are now scanned character by character — a quote is
escaped only after an odd-length backslash run.
"""
import importlib.util
import io
import sys
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

# lint-style.py runs its CLI loop at import time, so load it with an empty argv.
with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

HEADER = (
    "/-\n"
    "Copyright (c) 2026 nubs\n"
    "SPDX-License-Identifier: MIT OR Apache-2.0\n"
    "Authors: Test\n"
    "-/\n"
    "\n"
    "/-! Module docstring -/\n"
    "\n"
)


def string_flags(lines: list[str]) -> list[bool]:
    """`annotate_strings` verdict per line (True = inside a string literal)."""
    return [flag for _, _, flag in lint_style.annotate_strings(enumerate(lines, 1))]


def lint_errors(source: str) -> str:
    """Captured linter output for `source` written to a temporary file."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Probe.lean"
        path.write_text(source, encoding="utf-8")
        lint_style.new_exceptions = False
        buffer = io.StringIO()
        with redirect_stdout(buffer):
            lint_style.lint(path)
        return buffer.getvalue()


class AnnotateStringsTests(unittest.TestCase):
    def test_three_unescaped_quotes_toggle_string_state(self):
        # `"foo" "bar` opens a string again: the continuation line is in a
        # string, and the closing quote ends it.
        self.assertEqual(
            string_flags(['"foo" "bar\n', "still string\n", '" end\n']),
            [True, True, True])

    def test_five_unescaped_quotes_toggle_string_state(self):
        self.assertEqual(
            string_flags(['"a" ++ "b" ++ "c\n', 'more"\n', "code\n"]),
            [True, True, False])

    def test_escaped_quotes_do_not_toggle(self):
        # `"a\"b"` has three quote characters but only two unescaped ones.
        self.assertEqual(string_flags(['"a\\"b"\n', "code\n"]), [True, False])

    def test_quote_after_even_backslash_run_is_unescaped(self):
        # `"a\\" ++ "b` — the middle quote follows TWO backslashes, so it is
        # NOT escaped: three unescaped quotes toggle the string state.
        self.assertEqual(
            string_flags(['"a\\\\" ++ "b\n', "still string\n", '" end\n']),
            [True, True, True])

    def test_quote_after_odd_backslash_run_is_escaped(self):
        # `"a\\\"b"` — the middle quote follows THREE backslashes, so it IS
        # escaped: only two unescaped quotes, no toggle.
        self.assertEqual(string_flags(['"a\\\\\\"b"\n', "code\n"]), [True, False])

    def test_even_unescaped_quotes_do_not_toggle(self):
        self.assertEqual(string_flags(['"a" ++ "b"\n', "code\n"]), [True, False])


class SetOptionCheckTests(unittest.TestCase):
    def test_forbidden_set_option_after_odd_quote_line_is_flagged(self):
        source = HEADER + (
            'def s : String :=\n'
            '  "a" ++ "b" ++ "c\n'
            '  more"\n'
            '\n'
            'set_option pp.all true in\n'
            'def t : Nat := 0\n'
        )
        self.assertIn("ERR_OPT", lint_errors(source))

    def test_forbidden_set_option_after_escaped_backslash_line_is_flagged(self):
        # The reviewer's case (PR #892): `"a\\" ++ "b` leaves a string open,
        # the next line's quote closes it, so the `set_option` after it is
        # real code and must be flagged — the old substring count let it
        # slip through by treating the quote after `\\` as escaped.
        source = HEADER + (
            'def s : String :=\n'
            '  "a\\\\" ++ "b\n'
            '  more"\n'
            '\n'
            'set_option pp.all true in\n'
            'def t : Nat := 0\n'
        )
        self.assertIn("ERR_OPT", lint_errors(source))

    def test_set_option_text_inside_a_string_is_not_flagged(self):
        source = HEADER + (
            'def s : String :=\n'
            '  "a" ++ "b\n'
            '  set_option pp.all true\n'
            '  "\n'
        )
        self.assertNotIn("ERR_OPT", lint_errors(source))


if __name__ == "__main__":
    unittest.main()
