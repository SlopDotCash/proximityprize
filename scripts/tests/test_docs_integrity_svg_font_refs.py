"""SVG font/text reference destinations must resolve like use/image.

``<use href>`` was checked, but ``<font-face-uri>``, ``<altGlyph>``,
``<glyphRef>``, ``<tref>`` and ``<prefetch>`` references -- which load
an external file by ``href``/``xlink:href`` -- were not, so a broken
local destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySvgFontRefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_svg_font_refs",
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
        for name in ("font.woff", "glyph.svg", "tref.svg", "prefetch.svg"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_font_and_text_refs_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<font-face-uri href="missing-font.woff"/>\n'
            '<altGlyph xlink:href="missing-glyph.svg#g"/>\n'
            '<glyphRef href="missing-glyphref.svg#g"/>\n'
            '<tref xlink:href="missing-tref.svg#t"/>\n'
            '<prefetch href="missing-prefetch.svg"/>\n')
        self.assertEqual(len(errors), 5)
        for name in ("missing-font.woff", "missing-glyph.svg",
                     "missing-glyphref.svg", "missing-tref.svg",
                     "missing-prefetch.svg"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<font-face-uri href="font.woff"/>\n'
            '<altGlyph xlink:href="glyph.svg#g"/>\n'
            '<glyphRef href="glyph.svg#g"/>\n'
            '<tref xlink:href="tref.svg#t"/>\n'
            '<prefetch href="prefetch.svg"/>\n'
            '<tref href="https://example.com/tref.svg#t"/>\n'
            '<altGlyph data-href="missing.svg"/>\n'
            '<prefetch href="prefetch.svg" href="missing.svg"/>\n'), [])


if __name__ == "__main__":
    unittest.main()
