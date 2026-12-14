"""A quoted HTML attribute value is text, not another attribute.

``<a title=" href='fake.md'" href="real.md">`` renders with the
destination ``real.md``; the ``href`` spelling inside the title is
prose. The checker searched the attribute text for the first
``href=`` spelling, so it reported the fake destination as broken
and never checked the real one. The same held for an ``<img>`` whose
``alt`` text quoted a ``src=`` spelling.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityQuotedAttributeTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_quoted_attribute",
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
        (self.root / "CONTRIBUTING.md").write_text(
            "# Contributing\n", encoding="utf-8")
        (self.root / "scripts" / "README.md").write_text(
            "# Scripts\n", encoding="utf-8")
        (self.root / "docs" / "guide.md").write_text(
            "# Guide\n", encoding="utf-8")
        (self.root / "diagram.png").write_text("png\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_quoted_attribute_text_is_not_the_destination(self):
        self.assertEqual(self.errors_for(
            "# Title\n\n"
            "<a title=\" href='missing.md'\" href=\"docs/guide.md\">guide</a>\n"
            "<img alt=' src=\"missing.png\"' src=\"diagram.png\">\n"), [])

    def test_real_destination_after_quoted_text_is_checked(self):
        errors = self.errors_for(
            "# Title\n\n"
            "<a title=\" href='docs/guide.md'\" href=\"missing.md\">guide</a>\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("missing.md", errors[0])


if __name__ == "__main__":
    unittest.main()
