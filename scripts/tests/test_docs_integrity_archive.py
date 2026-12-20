"""Archive destinations in docs must resolve like data destinations.

``<object data>`` was checked, but the ``archive`` attribute on
``<object>`` (space-separated) and ``<applet>`` (comma-separated) --
the archives preloaded for the embedded code -- was not, so a broken
archive destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityArchiveTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_archive",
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
        (self.root / "app.class").write_text("class\n", encoding="utf-8")
        (self.root / "lib.jar").write_text("jar\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_archive_entries_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<object data="app.class" '
            'archive="lib.jar missing-object.jar"></object>\n'
            '<applet archive="missing-a.jar,missing-b.jar"></applet>\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing-object.jar", "missing-a.jar", "missing-b.jar"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<object data="app.class" archive="lib.jar"></object>\n'
            '<applet archive="https://example.com/lib.jar"></applet>\n'
            '<object data="app.class" data-archive="missing.jar"></object>\n'
            '<applet archive="lib.jar" archive="missing.jar"></applet>\n'), [])


if __name__ == "__main__":
    unittest.main()
