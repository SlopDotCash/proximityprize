"""A comment glued to an import does not make the file a code file."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def import_only(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.import_only_check(lines, "x.lean")


class ImportOnlyCommentTests(unittest.TestCase):
    def test_comment_before_import_is_import_only(self):
        self.assertTrue(import_only("/- note -/ import Foo\nimport Bar\n"))
        self.assertTrue(import_only("/- note -/ public import Foo\n"))

    def test_comment_between_modifier_and_import(self):
        self.assertTrue(import_only("module\npublic /- note -/ import Foo\n"))
        self.assertTrue(import_only("import Foo /- note -/\n"))

    def test_code_after_comment_is_not_import_only(self):
        self.assertFalse(import_only("/- note -/ def foo : Nat := 1\n"))
        self.assertFalse(import_only("import Foo\ndef foo : Nat := 1\n"))
        self.assertTrue(import_only("import Foo\nimport Bar\n"))


if __name__ == "__main__":
    unittest.main()
