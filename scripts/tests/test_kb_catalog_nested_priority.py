"""Regression tests: priority instance whose priority expression nests parens."""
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


class NestedPriorityTests(unittest.TestCase):
    def test_parenthesised_priority_keeps_name(self):
        self.assertEqual(
            names("instance (priority := (100)) myInst : Foo where\n"), ["myInst"]
        )

    def test_priority_expression_with_nested_parens_keeps_name(self):
        self.assertEqual(
            names("instance (priority := 100 + (2 * 3)) myInst : Foo where\n"),
            ["myInst"],
        )

    def test_anonymous_nested_priority_stays_anonymous(self):
        result = names("instance (priority := (100)) : Foo where\n")
        self.assertEqual(len(result), 1)
        self.assertTrue(result[0].startswith("_anon_instance_"))

    def test_plain_priority_still_works(self):
        self.assertEqual(
            names("instance (priority := 100) myInst : Foo where\n"), ["myInst"]
        )


if __name__ == "__main__":
    unittest.main()
