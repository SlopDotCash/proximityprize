"""Anchor-fragment tests for ``check-docs-integrity.py``.

The checker stripped ``#fragment`` from local markdown links and only
verified that the target file exists, so a link to a renamed or deleted
heading passed the docs gate.  Fragments naming a heading (GitHub slug
rules) in the target document must resolve; broken ones must be reported.
"""

import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityAnchorTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_anchors",
            Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
        self.checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.checker)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.checker.REPO_ROOT = self.root
        self.checker.AGENTS_PATH = self.root / "AGENTS.md"
        self.checker.CLAUDE_PATH = self.root / "CLAUDE.md"
        (self.root / "docs").mkdir()
        (self.root / "scripts").mkdir()
        (self.root / "AGENTS.md").write_text("# Agents\n", encoding="utf-8")
        (self.root / "CONTRIBUTING.md").write_text("# Contributing\n", encoding="utf-8")
        (self.root / "scripts" / "README.md").write_text("# Scripts\n", encoding="utf-8")

    def write_readme(self, text: str) -> None:
        (self.root / "README.md").write_text(text, encoding="utf-8")

    def test_broken_same_file_anchor_reported(self):
        self.write_readme("# Title\n\n[missing](#no-such-heading)\n")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("Broken anchor in README.md: #no-such-heading", errors[0])

    def test_broken_cross_file_anchor_reported(self):
        (self.root / "docs" / "guide.md").write_text(
            "# Guide\n\n## Real Section\n", encoding="utf-8")
        self.write_readme(
            "# Title\n\n[ok](docs/guide.md#real-section)\n"
            "[bad](docs/guide.md#renamed-section)\n")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("#renamed-section", errors[0])

    def test_valid_anchors_pass(self):
        (self.root / "docs" / "guide.md").write_text(
            "# Guide\n\n## Tactic Mode & Performance!\n\n## Repeat\n\n"
            "## Repeat\n\nSetext Heading\n--------------\n\n"
            '<a id="explicit"></a>\n\n```\n## Fenced Heading\n```\n',
            encoding="utf-8")
        self.write_readme(
            "# Two Layers\n\n[self](#two-layers)\n"
            "[punct](docs/guide.md#tactic-mode--performance)\n"
            "[dup](docs/guide.md#repeat-1)\n"
            "[setext](docs/guide.md#setext-heading)\n"
            "[html](docs/guide.md#explicit)\n"
            "[file only](docs/guide.md)\n"
            "[external](https://example.com/page#whatever)\n")
        self.assertEqual(self.checker.check_markdown_links(), [])

    def test_fenced_heading_is_not_an_anchor(self):
        (self.root / "docs" / "guide.md").write_text(
            "# Guide\n\n```\n## Fenced Heading\n```\n", encoding="utf-8")
        self.write_readme("# Title\n\n[bad](docs/guide.md#fenced-heading)\n")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("#fenced-heading", errors[0])

    def test_heading_slug_uses_rendered_text(self):
        slug = self.checker.heading_slug
        self.assertEqual(slug("Fish &amp; Chips"), "fish--chips")
        self.assertEqual(slug("Foo &lt;Bar&gt;"), "foo-bar")
        self.assertEqual(slug("&#39;Quoted&#39;"), "quoted")
        self.assertEqual(slug("Cafe\u0301 Menu"), "cafe\u0301-menu")
        self.assertEqual(slug("A\tB"), "a-b")

    def test_duplicate_heading_suffixes_skip_taken_anchors(self):
        guide = self.root / "docs" / "guide.md"
        guide.write_text("# Foo\n\n# Foo\n\n# Foo 1\n\n# Foo\n",
                         encoding="utf-8")
        self.assertEqual(self.checker.markdown_anchors(guide),
                         {"foo", "foo-1", "foo-1-1", "foo-2"})

    def test_frontmatter_is_not_a_setext_heading(self):
        guide = self.root / "docs" / "guide.md"
        guide.write_text(
            "---\ntitle: My Page\ncanonical_url: https://example.com\n---\n"
            "\n# Real Heading\n", encoding="utf-8")
        self.assertEqual(self.checker.markdown_anchors(guide),
                         {"real-heading"})
        # A link to the invented frontmatter anchor is broken on GitHub.
        self.write_readme(
            "# Title\n\n[bad](docs/guide.md#canonical-url-https-example-com)\n")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("Broken anchor", errors[0])

    def test_reference_definitions_first_wins_and_containers_count(self):
        (self.root / "docs" / "guide.md").write_text("# Guide\n",
                                                     encoding="utf-8")
        # The duplicate [a] definition is inert in CommonMark; checking
        # it reported a destination no reader can reach.
        self.write_readme(
            "# Title\n\n[a]: docs/guide.md\n[a]: docs/missing.md\n"
            "[My  Label]: docs/guide.md\n[my label]: docs/missing.md\n"
            "\nUse [a] and [my label].\n")
        self.assertEqual(self.checker.check_markdown_links(), [])
        # Definitions inside a blockquote or list item are real and a
        # broken destination there must be reported.
        self.write_readme(
            "# Title\n\n> [b]: docs/missing.md\n\n- [c]: docs/also-missing.md\n")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 2)

    def test_explicit_html_anchors_in_all_spellings(self):
        guide = self.root / "docs" / "guide.md"
        guide.write_text(
            '# Guide\n\n<a ID="upper"></a>\n<a id=unquoted></a>\n'
            '<h2 id="heading-id">H</h2>\n<a name = "spaced"></a>\n'
            '<div data-id="not-an-anchor"></div>\n', encoding="utf-8")
        self.assertEqual(
            self.checker.markdown_anchors(guide),
            {"guide", "upper", "unquoted", "heading-id", "spaced"})


if __name__ == "__main__":
    unittest.main()
