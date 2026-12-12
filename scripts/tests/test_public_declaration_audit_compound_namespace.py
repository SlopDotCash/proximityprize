"""Compound namespaces open one scope per component in the public audit.

`parse_commands` tracks `namespace Outer.Inner` as two nested scopes, so
`end Inner` and `end Outer` close them one at a time and `end Outer.Inner`
closes both at once. The audit's visibility stack must mirror that, or it
desyncs from the namespace reported for later declarations: public
declarations after a partial close are missed, and private declarations
after a compound close leak in as public.
"""

from pathlib import Path
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from audit_public_declarations import public_declarations


class CompoundNamespaceVisibilityTests(unittest.TestCase):
    def names(self, source):
        return [record["name"] for record in public_declarations(source)]

    def test_compound_namespace_closed_one_component_at_a_time(self):
        self.assertEqual(
            self.names("module\npublic section\nnamespace Outer.Inner\n"
                       "def a := 1\nend Inner\ndef b := 2\nend Outer\n"
                       "def c := 3\nend\ndef d := 4\n"),
            ["Outer.Inner.a", "Outer.b", "c"])

    def test_compound_end_closes_separately_opened_namespaces(self):
        self.assertEqual(
            self.names("module\npublic section\nnamespace Outer\n"
                       "namespace Inner\ndef a := 1\nend Outer.Inner\n"
                       "end\ndef hidden := 2\n"),
            ["Outer.Inner.a"])

    def test_compound_namespace_closed_at_once_keeps_section_public(self):
        self.assertEqual(
            self.names("module\npublic section\nnamespace Outer.Inner\n"
                       "def a := 1\nend Outer.Inner\ndef b := 2\n"
                       "end\ndef hidden := 3\n"),
            ["Outer.Inner.a", "b"])

    def test_private_compound_namespace_stays_private_until_fully_closed(self):
        self.assertEqual(
            self.names("module\npublic section\nprivate namespace Outer.Inner\n"
                       "def a := 1\nend Inner\ndef b := 2\nend Outer\n"
                       "def c := 3\nend\ndef d := 4\n"),
            ["c"])


if __name__ == "__main__":
    unittest.main()
