"""A guillemet-quoted scope name joined to its keyword still opens/closes the scope.

Lean accepts `namespace«A»`, `section«S»` and `end«S»`: « is a token
boundary, the same spelling `lean_lexer._IMPORT_LINE` allows after
`import` (`import«Foo»`). The residual census scope regexes required
whitespace between the keyword and the name, so a joined namespace
recorded no prefix for its declarations, a joined section pushed no
frame (so its `end` popped the enclosing namespace), and a joined
`end«S»` popped nothing, leaving later declarations qualified by a
scope that had already closed.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census


class JoinedScopeNamesTest(unittest.TestCase):
    def test_joined_namespace_matches(self):
        m = residual_census.NAMESPACE_RE.match("namespace«A»")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "«A»")

    def test_joined_dotted_namespace_matches(self):
        m = residual_census.NAMESPACE_RE.match("namespace«A».B")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "«A».B")

    def test_joined_section_matches(self):
        m = residual_census.SECTION_RE.match("section«S»")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "«S»")

    def test_joined_end_matches(self):
        m = residual_census.END_RE.match("end«S»")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "«S»")

    def test_spaced_and_bare_controls_unchanged(self):
        self.assertEqual(
            residual_census.NAMESPACE_RE.match("namespace A").group(1), "A")
        self.assertIsNotNone(residual_census.SECTION_RE.match("section"))
        self.assertEqual(
            residual_census.SECTION_RE.match("section S").group(1), "S")
        self.assertIsNotNone(residual_census.END_RE.match("end"))
        self.assertEqual(residual_census.END_RE.match("end S").group(1), "S")

    def test_keyword_prefix_identifiers_do_not_match(self):
        self.assertIsNone(residual_census.NAMESPACE_RE.match("namespaceFoo"))
        self.assertIsNone(residual_census.SECTION_RE.match("sections"))
        self.assertIsNone(residual_census.END_RE.match("endFoo"))


if __name__ == "__main__":
    unittest.main()
