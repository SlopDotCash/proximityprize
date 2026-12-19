"""SVG reference destinations in docs must resolve like Markdown links.

`<use href>` and `<image href>` were checked, but the other SVG
elements that reference an external file by `href`/`xlink:href` --
`<feImage>`, `<mpath>`, `<textPath>`, `<linearGradient>` and
`<radialGradient>` -- were not, so a broken
`<linearGradient href="missing.svg#g">` in a maintained document
passed the gate although the rendered page loads that file.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySvgReferenceTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_svg_references",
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
        (self.root / "diagram.svg").write_text("<svg/>\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_svg_references_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<svg><feImage href="missing-filter.png"/>'
            '<mpath href="missing-path.svg#track"/>'
            '<textPath href="missing-text.svg#curve">x</textPath>'
            '<linearGradient href="missing-linear.svg#g"/>'
            '<radialGradient xlink:href="missing-radial.svg#g"/></svg>\n')
        self.assertEqual(len(errors), 5)
        for name in ("missing-filter.png", "missing-path.svg",
                     "missing-text.svg", "missing-linear.svg",
                     "missing-radial.svg"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_fragment_svg_references_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<svg><feImage href="diagram.svg"/>'
            '<linearGradient id="local"/><linearGradient href="#local"/>'
            '<radialGradient href="https://example.com/g.svg#g"/>'
            '<textPath href="diagram.svg#curve">x</textPath></svg>\n'), [])


if __name__ == "__main__":
    unittest.main()
