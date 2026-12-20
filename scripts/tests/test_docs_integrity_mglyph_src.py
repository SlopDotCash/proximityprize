"""MathML <mglyph src> destinations must resolve like image ones.

``<mglyph>`` represents a non-standard symbol by an image named
by its ``src`` attribute, but that destination was not checked,
so a broken local glyph file passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityMglyphSrcTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_mglyph_src",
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

    def test_broken_mglyph_src_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<math><mi><mglyph src="missing-glyph.png"'
            ' alt="x"/></mi></math>\n')
        self.assertEqual(len(errors), 1)
        self.assertIn("missing-glyph.png", errors[0])

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<math><mi><mglyph src="glyph.png" alt="x"/>'
            '<mglyph src="https://example.com/g.png" alt="y"/>'
            '<mglyph data-src="missing.png" alt="z"/>'
            '<mglyph src="glyph.png" src="missing.png" alt="w"/>'
            '</mi></math>\n'), [])


if __name__ == "__main__":
    unittest.main()
