"""Inline-style ``url(...)`` destinations in docs must resolve like links.

Only href/src-style attributes were checked, so a broken
``<div style="background:url(missing.png)">`` in a maintained
document passed the gate although the rendered page fetches
exactly that file.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityStyleUrlTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_style_url",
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
        (self.root / "bg.png").write_text("asset\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_style_urls_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<div style="background:url(missing.png)"></div>\n'
            "<span style=\"background: URL( 'missing-quoted.png' )\"></span>\n"
            '<p style="cursor:url(missing.cur),auto"></p>\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing.png", "missing-quoted.png", "missing.cur"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_style_urls_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<div style="background:url(bg.png)"></div>\n'
            '<div style="background:url(https://example.com/bg.png)"></div>\n'
            '<div style="background:url(data:image/png;base64,AAAA)"></div>\n'
            '<div style="/* url(missing.png) */ color:red"></div>\n'
            "<div style='content:\"url(missing.png)\"'></div>\n"
            '<div data-style="background:url(missing.png)"></div>\n'
            '<div style="color:red" style="background:url(missing.png)"></div>\n'),
            [])


if __name__ == "__main__":
    unittest.main()
