"""Tests for isolated_by_dot_semicolon_check string/comment handling."""

import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location(
    "lint_style", ROOT / "scripts" / "lint-style.py"
)
assert SPEC is not None and SPEC.loader is not None
lint_style = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(lint_style)


TEST_PATH = pathlib.Path("test.lean")


def run_check(content):
    lines = list(enumerate(content.splitlines(), 1))
    return lint_style.isolated_by_dot_semicolon_check(lines, TEST_PATH)


class IsolatedByDotSemicolonStringCommentTest(unittest.TestCase):
    def test_semicolon_inside_string_literal_is_ignored(self):
        line = 'def message : String := "expected ; got token"'
        errors, newlines = run_check(line + "\n")
        self.assertEqual(errors, [])
        self.assertEqual(newlines, [(1, line)])

    def test_dot_and_by_inside_doc_block_are_ignored(self):
        content = "/-!\n. exact trivial\nby\n-/\ntheorem foo : True := trivial\n"
        errors, _newlines = run_check(content)
        self.assertEqual(errors, [])

    def test_semicolon_inside_line_comment_is_ignored(self):
        content = "-- comment ; here\ntheorem foo : True := trivial\n"
        errors, _newlines = run_check(content)
        self.assertEqual(errors, [])

    def test_semicolon_in_code_is_still_flagged(self):
        content = "theorem foo : True := by trivial ; exact trivial\n"
        errors, _newlines = run_check(content)
        self.assertEqual(errors, [(lint_style.ERR_SEM, 1, TEST_PATH)])

    def test_dot_and_by_in_code_are_still_flagged(self):
        content = "theorem foo : True :=\n  . exact trivial\nby\n"
        errors, _newlines = run_check(content)
        self.assertEqual(
            errors,
            [(lint_style.ERR_DOT, 2, TEST_PATH), (lint_style.ERR_IBY, 3, TEST_PATH)],
        )


if __name__ == "__main__":
    unittest.main()
