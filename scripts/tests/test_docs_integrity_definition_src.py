"""SVG <definition-src href> destinations must resolve.

``<definition-src>`` inside ``<font-face>`` names the font
definition file by ``href``/``xlink:href`` (the xlink spelling
is required in SVG 1.1), but that destination was not checked,
so a broken local definition file passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityDefinitionSrcTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_definition_src",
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
        for name in ("guide.md", "glyph.png", "filters.svg", "font.svg"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_definition_src_hrefs_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<svg><font-face>'
            '<definition-src xlink:href="missing-font.svg#def"/>'
            '<definition-src href="missing-other.svg#def"/>'
            '</font-face></svg>\n')
        self.assertEqual(len(errors), 2)
        self.assertTrue(any("missing-font.svg" in e for e in errors))
        self.assertTrue(any("missing-other.svg" in e for e in errors))

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<svg><font-face>'
            '<definition-src xlink:href="font.svg#def"/>'
            '<definition-src href="font.svg#def"/>'
            '<definition-src href="https://example.com/f.svg#def"/>'
            '<definition-src data-href="missing.svg#def"/>'
            '</font-face></svg>\n'), [])


if __name__ == "__main__":
    unittest.main()
