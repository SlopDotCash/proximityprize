"""Link `ping` destinations in docs must resolve like Markdown links.

Only `href` was checked on `<a>`/`<area>`, so a `ping` list naming a
missing local page passed the gate although a browser POSTs to exactly
those URLs when the link is followed.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityPingTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_ping",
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
        (self.root / "track.html").write_text("track\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_ping_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<a href="README.md" ping="missing-a.html '
            'https://example.com/ping missing-b.html">self</a>\n'
            '<area href="README.md" ping="missing-c.html">\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing-a.html", "missing-b.html", "missing-c.html"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_and_external_ping_destinations_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<a href="README.md" '
            'ping="track.html https://example.com/ping">self</a>\n'
            '<div ping="missing.html"></div>\n'), [])


if __name__ == "__main__":
    unittest.main()
