import importlib.util
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location(
        "lint_style", SCRIPTS / "lint-style.py"
    )
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

PATH = Path("Probe.lean")


def numbered(source):
    return list(enumerate(source.splitlines(True), 1))


class StringOnLineTests(unittest.TestCase):
    def test_forbidden_set_option_with_string_on_line_is_flagged(self):
        errors, _ = lint_style.set_option_check(
            numbered('set_option pp.all true in def s : String := "x"\n'),
            PATH,
        )
        self.assertEqual(errors, [(lint_style.ERR_OPT, 1, PATH)])

    def test_allowed_set_option_with_string_on_line_passes(self):
        errors, _ = lint_style.set_option_check(
            numbered(
                'set_option maxHeartbeats 1000 in def s : String := "x"\n'
            ),
            PATH,
        )
        self.assertEqual(errors, [])

    def test_set_option_inside_multiline_string_still_ignored(self):
        errors, _ = lint_style.set_option_check(
            numbered(
                'def s : String := "a\n'
                "set_option pp.all true\n"
                'b"\n'
            ),
            PATH,
        )
        self.assertEqual(errors, [])

    def test_semicolon_in_code_with_string_on_line_is_flagged(self):
        errors, _ = lint_style.isolated_by_dot_semicolon_check(
            numbered(
                "theorem t : True := by trivial ; exact trivial\n"
                'def s : String := "x" ; def u : Nat := 0\n'
            ),
            PATH,
        )
        self.assertEqual(
            errors,
            [
                (lint_style.ERR_SEM, 1, PATH),
                (lint_style.ERR_SEM, 2, PATH),
            ],
        )

    def test_semicolon_inside_string_or_comment_still_ignored(self):
        errors, _ = lint_style.isolated_by_dot_semicolon_check(
            numbered(
                'def s : String := "expected ; got token"\n'
                "def u : Nat := 0 /- ; -/\n"
            ),
            PATH,
        )
        self.assertEqual(errors, [])

    def test_fixes_only_edit_live_punctuation(self):
        lines = numbered(
            '  /- . note -/ . exact "a ; b"; done ; done ; done\n'
            'def «a ; b» := 0 /- note -/; done\n'
        )
        errors, fixed = lint_style.isolated_by_dot_semicolon_check(lines, PATH)
        self.assertEqual(errors, [(lint_style.ERR_DOT, 1, PATH),
                                  (lint_style.ERR_SEM, 1, PATH)])
        self.assertEqual(fixed[0][1], '  /- . note -/ · exact "a ; b"; done; done; done\n')
        self.assertEqual(fixed[1], lines[1])

    def test_newline_free_input_preserves_line_comment_boundaries(self):
        errors, _ = lint_style.set_option_check(
            [(1, "-- note"), (2, "set_option pp.all true")], PATH)
        self.assertEqual(errors, [(lint_style.ERR_OPT, 2, PATH)])

    def test_dot_line_with_string_is_flagged(self):
        errors, _ = lint_style.isolated_by_dot_semicolon_check(
            numbered('theorem t : True := by\n  . exact "x"\n'),
            PATH,
        )
        self.assertEqual(errors, [(lint_style.ERR_DOT, 2, PATH)])


if __name__ == "__main__":
    unittest.main()
