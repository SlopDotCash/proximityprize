"""HTML link tests for ``check-docs-integrity.py``.

Raw HTML is rendered Markdown, but only the Markdown link forms were
checked: ``<a href="missing.md">`` and ``<img src="missing.png">``
passed the gate although their Markdown spellings are rejected.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityHtmlLinkTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_html",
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
        (self.root / "docs" / "guide.md").write_text("# Guide\n", encoding="utf-8")
        (self.root / "diagram.png").write_text("png\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_html_link_and_image_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<a href="missing.md">guide</a>\n'
            '<img src="missing.png" alt="diagram">\n')
        self.assertEqual(len(errors), 2)
        self.assertTrue(any("missing.md" in error for error in errors))
        self.assertTrue(any("missing.png" in error for error in errors))

    def test_valid_and_external_html_destinations_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<a href="docs/guide.md">guide</a>\n'
            '<img src="diagram.png" alt="diagram">\n'
            '<a href="https://example.com/missing.md">external</a>\n'
            '<a href="#title">anchor</a>\n'
            '<div data-href="missing.md"></div>\n'), [])

    def test_html_in_fence_and_code_span_is_not_checked(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n```\n<a href="missing.md">x</a>\n```\n\n'
            '`<img src="missing.png">`\n'), [])


if __name__ == "__main__":
    unittest.main()
