"""A raw string after a numeric literal must not hide a forbidden set_option.

Lean ends a numeric token before `r`, so `1r#"a"b"#`, `1e5r#"a"b"#` and
`0x1r#"a"b"#` are a number followed by a raw string whose text holds a
quote. `annotate_strings` rejected every `r` preceded by an alphanumeric
character as the tail of an identifier, read the raw text as a plain
string instead, and left a phantom string open over the following lines:
a forbidden `set_option` there escaped ERR_OPT. An identifier ending in
a digit (`x1r"..."`) is still one name followed by a plain string.
"""
import importlib.util
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

PATH = Path("Probe.lean")


def set_option_errors(lines):
    errors, _ = lint_style.set_option_check(list(enumerate(lines, 1)), PATH)
    return errors


class RawAfterNumberTests(unittest.TestCase):
    def test_raw_string_after_number_does_not_hide_set_option(self):
        for number in ("1", "1e5", "0x1"):
            with self.subTest(number=number):
                self.assertEqual(
                    set_option_errors([
                        f'fooSci {number}r#"a"b"#\n',
                        "set_option pp.all true in\n",
                        "def t : Nat := 0\n",
                    ]),
                    [(lint_style.ERR_OPT, 2, PATH)])

    def test_identifier_ending_in_digit_is_not_a_raw_opener(self):
        # `x1r"a\"b"` is the identifier `x1r` and a plain string with an
        # escaped quote; the next line is code either way, and a
        # `set_option` inside a following string stays unflagged.
        self.assertEqual(
            set_option_errors([
                'def s := x1r"a\\"b"\n',
                "set_option profiler true in\n",
                "def t : Nat := 0\n",
            ]),
            [(lint_style.ERR_OPT, 2, PATH)])


if __name__ == "__main__":
    unittest.main()
