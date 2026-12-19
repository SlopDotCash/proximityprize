"""Meta refresh destinations in docs must resolve like Markdown links.

`<meta http-equiv="refresh" content="0; url=guide.md">` navigates the
rendered page to guide.md, but the checker only looked at href/src-style
attributes, so a broken refresh destination passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityMetaRefreshTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_meta_refresh",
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
        (self.root / "guide.md").write_text("# Guide\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_meta_refresh_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<meta http-equiv="refresh" content="0; url=missing.md">\n'
            "<meta http-equiv='REFRESH' content=\"5; URL='also-missing.md'\">\n"
            '<meta content="0;missing-bare.md" http-equiv="refresh">\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing.md", "also-missing.md", "missing-bare.md"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_meta_refresh_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<meta http-equiv="refresh" content="0; url=guide.md">\n'
            '<meta http-equiv="refresh" content="30">\n'
            '<meta http-equiv="refresh" content="0; url=https://example.com/guide.md">\n'
            '<meta name="description" content="0; url=missing.md">\n'), [])


if __name__ == "__main__":
    unittest.main()
