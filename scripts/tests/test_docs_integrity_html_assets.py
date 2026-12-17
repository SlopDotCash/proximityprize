"""HTML asset destinations in docs must resolve like Markdown links.

Only `<a href>` and `<img src>` were checked, so a broken
`<script src>`, `<link href>`, `<source srcset>`, `<video poster>`
or `<iframe src>` in a maintained document passed the gate although
the rendered page loads exactly those files.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityHtmlAssetTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_html_assets",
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
        for name in ("app.js", "style.css", "wide.png", "poster.png"):
            (self.root / name).write_text("asset\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_html_assets_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<script src="missing.js"></script>\n'
            '<link rel="stylesheet" href="missing.css">\n'
            '<source srcset="missing-wide.png 2x">\n'
            '<video poster="missing-poster.png" src="missing.mp4"></video>\n'
            '<iframe src="missing-frame.html"></iframe>\n')
        self.assertEqual(len(errors), 6)
        for name in ("missing.js", "missing.css", "missing-wide.png",
                     "missing-poster.png", "missing.mp4", "missing-frame.html"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_html_assets_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<script src="app.js"></script>\n'
            '<link rel="stylesheet" href="style.css">\n'
            '<img srcset="wide.png 1x, https://example.com/wide.png 2x">\n'
            '<video poster="poster.png"></video>\n'
            '<div data-src="missing.js"></div>\n'
            '<a title="href=missing.md" href="README.md">self</a>\n'), [])


if __name__ == "__main__":
    unittest.main()
