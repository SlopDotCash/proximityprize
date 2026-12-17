#!/usr/bin/env python3
"""Docstring excerpts in the dedup report must not inject Markdown.

The report escaped backticks/brackets in names and link text, but
the docstring excerpt was embedded raw: a docstring containing
`[click](https://…)` or `**bold**` rendered as a live link /
emphasis in the generated report instead of quoted text.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


def catalog(doc):
    decl = {"short_name": "foo", "name": "A.foo", "kind": "theorem",
            "namespace": "A", "doc": doc, "line": 1}
    other = dict(decl, name="B.foo", namespace="B")
    return {"files": {"ArkLib/A.lean": {"declarations": [decl]},
                      "ArkLib/B.lean": {"declarations": [other]}},
            "stats": {"ArkLib": {"files": 2, "declarations": 2}}}


class DedupExcerptEscapingTests(unittest.TestCase):
    def test_excerpt_markdown_is_escaped_in_report(self):
        report = dedup.build_report(
            catalog("See [click](https://evil.example) and **bold** `code`"))
        self.assertNotIn("[click](https://evil.example)", report)
        self.assertIn("\\[click\\]", report)
        self.assertNotIn("**bold**", report)

    def test_plain_excerpt_unchanged(self):
        self.assertEqual(
            dedup._doc_excerpt("A plain docstring here."),
            "A plain docstring here.")


if __name__ == "__main__":
    unittest.main()
