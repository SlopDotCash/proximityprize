"""SVG a/script reference destinations must resolve like use/image.

``<a href>`` and ``<script src>`` were checked, but the SVG spellings
-- ``<a xlink:href>``, ``<script href>`` and ``<script xlink:href>``,
which load/link an external file -- were not, so a broken local
destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySvgAScriptRefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_svg_a_script_refs",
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
        for name in ("guide.md", "app.js"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_svg_a_and_script_refs_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<svg><a xlink:href="missing-guide.md">x</a>'
            '<script href="missing-app.js"/>'
            '<script xlink:href="missing-legacy.js"/></svg>\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing-guide.md", "missing-app.js",
                     "missing-legacy.js"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<svg><a xlink:href="guide.md">x</a>'
            '<script href="app.js"/>'
            '<script xlink:href="https://example.com/app.js"/>'
            '<a data-href="missing.md">x</a>'
            '<script href="app.js" href="missing.js"/></svg>\n'), [])


if __name__ == "__main__":
    unittest.main()
