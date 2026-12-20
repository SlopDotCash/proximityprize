"""SVG color-profile/definition-src src destinations must resolve.

``<color-profile src>`` names an ICC profile and
``<definition-src src>`` a definitions document, but those
destinations were not checked, so broken local files passed."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySvgSrcTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_svg_src",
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
        for name in ("guide.md", "ok.html", "ok.icc", "ok.svg", "ok.xml"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_destinations_are_checked(self):
        errors = self.errors_for('# Title\n\n<color-profile src="missing.icc"/><definition-src src="missing.svg"/>\n')
        self.assertEqual(len(errors), 2)
        self.assertTrue(any('missing.icc' in e for e in errors))
        self.assertTrue(any('missing.svg' in e for e in errors))

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for('# Title\n\n<color-profile src="ok.icc"/><definition-src src="https://example.com/defs.svg"/><color-profile data-src="missing.icc"/><definition-src src="ok.svg" src="missing.svg"/>\n'), [])


if __name__ == "__main__":
    unittest.main()
