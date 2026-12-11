"""Public declarations behind attributes with nested brackets stay public."""
from pathlib import Path
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from audit_public_declarations import public_declarations


class NestedAttributeTests(unittest.TestCase):
    def names(self, source):
        return [record["name"] for record in public_declarations(source)]

    def test_nested_bracket_attribute_before_public_def(self):
        source = ("module\n"
                  "@[foo [bar]] public def visible := 1\n"
                  "@[foo (x := [1, 2])] public def alsoVisible := 2\n"
                  "def hidden := 3\n")
        self.assertEqual(self.names(source), ["visible", "alsoVisible"])

    def test_nested_bracket_attribute_before_public_section(self):
        source = ("module\n"
                  "@[foo [bar]] public section\n"
                  "def exposed := 1\n"
                  "end\n"
                  "def hidden := 2\n")
        self.assertEqual(self.names(source), ["exposed"])

    def test_plain_and_multiple_attributes_unchanged(self):
        source = ("module\n"
                  "@[expose] public def plain := 1\n"
                  "@[foo] @[bar [baz]] public def multi := 2\n")
        self.assertEqual(self.names(source), ["plain", "multi"])


if __name__ == "__main__":
    unittest.main()
