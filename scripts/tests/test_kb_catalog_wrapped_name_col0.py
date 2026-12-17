"""Regression tests: declaration name wrapped to column 0 of the next line."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
sys.path.insert(0, str(SCRIPTS_DIR))
import extract_declarations


def names(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "T.lean"
        path.write_text(source, encoding="utf-8")
        return [d["name"] for d in extract_declarations.parse_file(path)]


class WrappedNameColumnZeroTests(unittest.TestCase):
    def test_name_at_column_zero(self):
        self.assertEqual(names("theorem\nfoo : True := trivial\n"), ["foo"])

    def test_bare_name_at_column_zero(self):
        self.assertEqual(names("theorem\nfoo\n  : True := trivial\n"), ["foo"])

    def test_next_declaration_is_not_swallowed_as_name(self):
        self.assertEqual(
            names("theorem\ninstance : Foo where\n"),
            ["_anon_theorem_1", "_anon_instance_2"],
        )

    def test_indented_wrapped_name_still_works(self):
        self.assertEqual(names("theorem\n  foo : True := trivial\n"), ["foo"])


if __name__ == "__main__":
    unittest.main()
