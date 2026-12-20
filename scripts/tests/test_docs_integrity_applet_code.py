"""Applet code/object destinations in docs must resolve like embed src.

``<embed src>`` and ``<object data>`` were checked, but an
``<applet>``'s ``code`` class and serialized ``object`` file -- the
code actually loaded for the applet -- were not, so a broken local
class destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityAppletCodeTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_applet_code",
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
        (self.root / "App.class").write_text("class\n", encoding="utf-8")
        (self.root / "state.ser").write_text("state\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_code_and_object_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<applet code="Missing.class"></applet>\n'
            '<applet object="missing.ser"></applet>\n')
        self.assertEqual(len(errors), 2)
        for name in ("Missing.class", "missing.ser"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<applet code="App.class" object="state.ser"></applet>\n'
            '<applet code="https://example.com/App.class"></applet>\n'
            '<applet data-code="Missing.class"></applet>\n'
            '<applet code="App.class" code="Missing.class"></applet>\n'), [])


if __name__ == "__main__":
    unittest.main()
