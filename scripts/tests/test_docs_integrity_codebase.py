"""Codebase destinations in docs must resolve like data destinations.

``<object data>`` was checked, but the legacy ``codebase`` attribute on
``<object>`` and ``<applet>`` -- the base URL of the embedded code --
was not, so a broken codebase destination in a maintained document
passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityCodebaseTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_codebase",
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
        (self.root / "classes").mkdir()

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_codebase_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<object data="app.class" '
            'codebase="missing-object-classes"></object>\n'
            '<applet codebase="missing-applet-classes"></applet>\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-object-classes", "missing-applet-classes"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_codebase_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<object data="app.class" '
            'codebase="classes"></object>\n'
            '<applet codebase="https://example.com/classes"></applet>\n'
            '<object data="app.class" '
            'data-codebase="missing-classes"></object>\n'
            '<applet codebase="classes" '
            'codebase="missing-classes"></applet>\n'), [])


if __name__ == "__main__":
    unittest.main()
