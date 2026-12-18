"""A UTF-8 BOM must not hide the first line of a Markdown document.

Editors that save UTF-8 with a byte-order mark produce a file GitHub
renders normally, but the checker read the BOM as content: a first-line
``# Title`` heading produced no ``#title`` anchor, a first-line
reference definition was never checked, and BOM-prefixed YAML
frontmatter was treated as Markdown, so its link-shaped values were
reported as broken links.
"""

import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityBomTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_bom",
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

    def write_readme_bytes(self, data: bytes) -> None:
        (self.root / "README.md").write_bytes(data)

    def test_bom_first_heading_anchors(self):
        self.write_readme_bytes(
            b"\xef\xbb\xbf# Title\n\n[self](#title)\n")
        self.assertEqual([], self.checker.check_markdown_links())

    def test_bom_frontmatter_is_not_markdown(self):
        self.write_readme_bytes(
            b"\xef\xbb\xbf---\ntitle: [bad](missing.md)\n---\n"
            b"# Real\n\n[ok](#real)\n")
        self.assertEqual([], self.checker.check_markdown_links())

    def test_bom_reference_definition_is_checked(self):
        self.write_readme_bytes(
            b"\xef\xbb\xbf[guide]: docs/guide.md\n\n[go][guide]\n")
        errors = self.checker.check_markdown_links()
        self.assertEqual(1, len(errors))
        self.assertIn("Broken link in README.md: docs/guide.md", errors[0])


if __name__ == "__main__":
    unittest.main()
