"""
Webview preload destinations must resolve like script src.

A ``<webview preload="...">`` names a script Electron loads
into the guest page, but webview was missing from the checked
URL attributes, so a broken local preload passed the gate. A
preload attribute on other elements stays inert.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityWebviewPreloadTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_webview_preload",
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
        for name in ("guide.md", "app.css", "diagram.png", "card.png",
                     "player.html", "tile.png", "preload.js"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_destinations_are_checked(self):
        errors = self.errors_for('# Title\n\n<webview preload="missing.js"></webview><webview preload="also-missing.js"></webview>\n')
        self.assertEqual(len(errors), 2)
        for name in ('missing.js', 'also-missing.js'):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for('# Title\n\n<webview preload="preload.js"></webview><webview preload="https://example.com/p.js"></webview><div preload="missing.js"></div>\n'), [])


if __name__ == "__main__":
    unittest.main()
