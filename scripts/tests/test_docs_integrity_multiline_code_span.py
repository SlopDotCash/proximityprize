"""A code span wrapping onto the next line is still a code span.

The checker blanked only same-line code spans, so a link quoted inside
a wrapped span was checked as a real link and reported broken. Its
comment guard likewise only looked for closing backticks on the same
line, so a literal ``<!--`` inside a wrapped span opened an HTML
comment that swallowed every heading after it. The kb lint already
handles wrapped spans; the docs checker must agree with it.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "docs_integrity", Path(__file__).parents[1] / "check-docs-integrity.py")
docs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(docs)


class MultilineCodeSpanTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        docs.REPO_ROOT = self.root
        docs.AGENTS_PATH = self.root / "AGENTS.md"
        docs.CLAUDE_PATH = self.root / "CLAUDE.md"
        (self.root / "docs").mkdir()
        (self.root / "scripts").mkdir()
        (self.root / "AGENTS.md").write_text("# Agents\n", encoding="utf-8")
        (self.root / "CONTRIBUTING.md").write_text("# Contributing\n",
                                                   encoding="utf-8")
        (self.root / "scripts" / "README.md").write_text("# Scripts\n",
                                                         encoding="utf-8")

    def write_readme(self, text: str) -> None:
        (self.root / "README.md").write_text(text, encoding="utf-8")

    def anchors(self, text: str) -> set[str]:
        guide = self.root / "docs" / "guide.md"
        guide.write_text(text, encoding="utf-8")
        return docs.markdown_anchors(guide)

    def test_link_inside_wrapped_span_is_not_checked(self):
        self.write_readme("# Title\n\nUse `[x](missing.md)\ncontinued` here\n")
        self.assertEqual(docs.check_markdown_links(), [])

    def test_escaped_tick_and_heading_do_not_hide_real_links(self):
        for first in ("# Heading `open", "escaped \\`open"):
            with self.subTest(first=first):
                self.write_readme(first + "\n[x](missing.md)`\n")
                errors = docs.check_markdown_links()
                self.assertEqual(len(errors), 1)
                self.assertIn("missing.md", errors[0])

    def test_literal_comment_opener_in_wrapped_span(self):
        self.assertEqual(
            self.anchors("prose `code\n<!-- literal\nmore` end\n\n"
                         "## Real Heading\n"),
            {"real-heading"})

    def test_longer_run_does_not_close_a_wrapped_span(self):
        self.write_readme("`span\n`` still code [x](missing.md)\nend` done\n")
        self.assertEqual(docs.check_markdown_links(), [])

    def test_unmatched_opener_does_not_cross_a_blank_line(self):
        self.write_readme("`unclosed\n\n[x](missing.md)\n")
        errors = docs.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("missing.md", errors[0])

    def test_heading_interrupts_an_unmatched_opener(self):
        self.assertEqual(
            self.anchors("`code\n## Heading\n[x](missing.md)`\n"),
            {"heading"})
        (self.root / "docs" / "guide.md").write_text("# Guide\n",
                                                     encoding="utf-8")
        self.write_readme("`code\n## Heading\n[x](missing.md)`\n")
        errors = docs.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("missing.md", errors[0])

    def test_real_comment_after_wrapped_span_still_stripped(self):
        self.assertEqual(
            self.anchors("prose `code\nspan` <!-- hidden\n## Hidden\n-->\n"
                         "## Visible\n"),
            {"visible"})

    def test_same_line_span_still_blanks_its_link(self):
        self.write_readme("Use `[x](missing.md)` and [y](docs/guide.md)\n")
        (self.root / "docs" / "guide.md").write_text("# Guide\n",
                                                     encoding="utf-8")
        self.assertEqual(docs.check_markdown_links(), [])


if __name__ == "__main__":
    unittest.main()
