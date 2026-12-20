"""Head profile destinations in docs must resolve like link destinations.

``<link href>`` was checked, but the ``profile`` attribute on
``<head>`` -- a whitespace-separated list of metadata-profile URIs --
was not, so a broken local profile destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityHeadProfileTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_head_profile",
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
        (self.root / "profile.html").write_text("profile\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_profile_entries_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<head profile="profile.html missing-a.html '
            'missing-b.html"></head>\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-a.html", "missing-b.html"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<head profile="profile.html '
            'https://example.com/profile"></head>\n'
            '<head data-profile="missing.html"></head>\n'
            '<head profile="profile.html" profile="missing.html"></head>\n'),
            [])


if __name__ == "__main__":
    unittest.main()
