"""Markdown files with a non-lowercase extension must not escape the docs gate.

GitHub renders ``.MD`` and ``.markdown`` as Markdown, but the checker globbed
case-sensitive ``*.md``: a ``docs/guide.MD`` with broken links was never
link-checked, and ``ArkLib/notes.MD`` passed the no-Markdown-under-ArkLib
check.
"""
import importlib.util
import tempfile
import unittest
from pathlib import Path


class DocsIntegrityMarkdownExtensionTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_ext",
            Path(__file__).parents[1] / "check-docs-integrity.py")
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
        (self.root / "ArkLib").mkdir()
        (self.root / "AGENTS.md").write_text("# Agents\n", encoding="utf-8")
        (self.root / "README.md").write_text("# Title\n", encoding="utf-8")
        (self.root / "CONTRIBUTING.md").write_text("# Contributing\n", encoding="utf-8")
        (self.root / "scripts" / "README.md").write_text("# Scripts\n", encoding="utf-8")

    def test_uppercase_extension_doc_links_are_checked(self):
        (self.root / "docs" / "guide.MD").write_text(
            "[bad](missing.md)\n", encoding="utf-8")
        (self.root / "docs" / "notes.markdown").write_text(
            "[bad](also-missing.md)\n", encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 2, errors)
        self.assertTrue(any("docs/guide.MD" in e for e in errors), errors)
        self.assertTrue(any("docs/notes.markdown" in e for e in errors), errors)

    def test_uppercase_extension_markdown_under_arklib_is_reported(self):
        (self.root / "ArkLib" / "notes.MD").write_text("# Notes\n", encoding="utf-8")
        (self.root / "ArkLib" / "more.markdown").write_text("# More\n", encoding="utf-8")
        errors = self.checker.check_lean_tree_markdown()
        self.assertEqual(
            errors,
            ["Markdown belongs outside ArkLib: ArkLib/more.markdown",
             "Markdown belongs outside ArkLib: ArkLib/notes.MD"])

    def test_anchor_into_markdown_extension_target_is_checked(self):
        (self.root / "docs" / "guide.markdown").write_text(
            "# Guide\n", encoding="utf-8")
        (self.root / "README.md").write_text(
            "# Title\n\n[bad](docs/guide.markdown#no-such-heading)\n",
            encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("Broken anchor", errors[0])


if __name__ == "__main__":
    unittest.main()
