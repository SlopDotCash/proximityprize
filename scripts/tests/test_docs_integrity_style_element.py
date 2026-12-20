"""<style> element destinations must resolve like attribute ones.

Inline ``style="...url(...)..."`` destinations and ``<link href>``
were checked, but a ``<style>`` element's ``@import`` and
``url(...)`` destinations -- fetched when the rendered page loads
-- were not, so a broken local stylesheet or background passed
the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityStyleElementTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_style_element",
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
        for name in ("guide.md", "app.css", "diagram.png", "card.png"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()


    def test_broken_style_element_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<style>@import "missing.css";'
            ' .x { background: url(missing.png); }'
            " @import url('also-missing.css');</style>\n")
        self.assertEqual(len(errors), 3)
        for name in ("missing.css", "missing.png", "also-missing.css"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<style type="text/css">@import "app.css";'
            ' .x { background: url("diagram.png"); }'
            ' .y { background: url(https://example.com/x.png); }'
            ' /* url(commented.png) */'
            ' .z { content: "url(quoted.png)"; }</style>'
            '<style type="text/plain">@import "missing.css";</style>\n'),
            [])


if __name__ == "__main__":
    unittest.main()
