"""Object classid destinations in docs must resolve like object data.

``<object data>`` was checked, but its ``classid`` -- the
implementation loaded for the object -- was not, so a broken local
class destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityObjectClassidTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_object_classid",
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
        (self.root / "Widget.class").write_text("class\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_classid_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<object classid="Missing.class"></object>\n')
        self.assertEqual(len(errors), 1)
        self.assertTrue(any("Missing.class" in e for e in errors))

    def test_valid_external_scheme_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<object classid="Widget.class"></object>\n'
            '<object classid="https://example.com/Widget.class"></object>\n'
            '<object classid="clsid:12345678-1234-1234-1234-123456789abc"></object>\n'
            '<object data-classid="Missing.class"></object>\n'
            '<object classid="Widget.class" classid="Missing.class"></object>\n'), [])


if __name__ == "__main__":
    unittest.main()
