"""A quoted name with edge spaces keeps them in the report code span.

CommonMark strips one leading and one trailing space from a code
span whose content has both, so wrapping a declaration named
``« foo »`` in single backticks rendered it as ``foo`` -- a different
name from the one in the catalog. Padding the span one more space
keeps the edge spaces, as the backtick padding already does.
"""

import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from find_dedup_candidates import _code_span, render_short_name_report


class CodeSpanSpaceTests(unittest.TestCase):
    def test_edge_spaces_are_padded(self):
        self.assertEqual(_code_span(" foo "), "`  foo  `")

    def test_plain_and_backtick_spans_unchanged(self):
        self.assertEqual(_code_span("foo"), "`foo`")
        self.assertEqual(_code_span("`foo`"), "`` `foo` ``")
        self.assertEqual(_code_span("  "), "`  `")

    def test_spaced_short_name_heading_keeps_its_spaces(self):
        decl = {"kind": "theorem", "name": "Ns.« foo »", "namespace": "Ns",
                "line": 1, "doc": ""}
        groups = {" foo ": [dict(decl, file="A.lean"),
                             dict(decl, file="B.lean")]}
        lines = render_short_name_report(groups, 2)
        self.assertIn("### `  foo  ` (2 declarations, 2 files)", lines)


if __name__ == "__main__":
    unittest.main()
