"""Usemap hash-name references must resolve to a map in the document.

``<img usemap="#missing">`` (and the input/object spellings)
names an image map by fragment, but that reference was not
checked, so a broken map reference passed the gate; a valid
``<map name=...>`` target must count as an anchor."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityUsemapTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_docsintegrityusemaptests",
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
        for name in ("guide.md", "ok.html", "ok.png"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_destinations_are_checked(self):
        errors = self.errors_for('# Title\n\n<img src="ok.png" usemap="#missing"><input type="image" src="ok.png" usemap="#also-missing"><object data="ok.html" usemap="#third-missing"></object>\n')
        self.assertEqual(len(errors), 3)
        self.assertTrue(any('#missing' in e for e in errors))
        self.assertTrue(any('#also-missing' in e for e in errors))
        self.assertTrue(any('#third-missing' in e for e in errors))

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for('# Title\n\n<map name="nav"><area href="guide.md" alt="Guide"></map><img src="ok.png" usemap="#nav"><img src="ok.png" data-usemap="#missing"><img src="ok.png" usemap="#nav" usemap="#missing">\n'), [])


if __name__ == "__main__":
    unittest.main()
