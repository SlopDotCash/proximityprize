"""SVG pattern/cursor/color-profile destinations must resolve like use/image.

``<use href>`` was checked, but ``<pattern>``, ``<cursor>`` and
``<color-profile>`` references -- which load an external file by
``href``/``xlink:href`` -- were not, so a broken local destination
passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySvgPatternCursorTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_svg_pattern_cursor",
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
        (self.root / "pattern.svg").write_text("<svg/>\n", encoding="utf-8")
        (self.root / "cursor.svg").write_text("<svg/>\n", encoding="utf-8")
        (self.root / "profile.icc").write_text("icc\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_pattern_cursor_and_color_profile_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<pattern href="missing-pattern.svg#p"/>\n'
            '<cursor xlink:href="missing-cursor.svg#c"/>\n'
            '<color-profile href="missing-profile.icc"/>\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing-pattern.svg", "missing-cursor.svg",
                     "missing-profile.icc"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<pattern href="pattern.svg#p"/>\n'
            '<cursor xlink:href="cursor.svg#c"/>\n'
            '<color-profile href="profile.icc"/>\n'
            '<pattern href="https://example.com/pattern.svg#p"/>\n'
            '<cursor data-href="missing.svg"/>\n'
            '<pattern href="pattern.svg" href="missing.svg"/>\n'), [])


if __name__ == "__main__":
    unittest.main()
