"""An HTML anchor quoted in inline code is not an anchor in the document.

``markdown_anchors`` scanned the visible text for explicit HTML anchors
without blanking inline code spans, so a guide quoting
``<div id="ghost"></div>`` as an example exposed a ``ghost`` anchor and a
link to ``guide.md#ghost`` passed the docs gate even though no such
element exists in the rendered page. A real HTML anchor, and a heading
whose text contains a code span, must still count.
"""

import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityInlineCodeAnchorTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_inline_code_anchor",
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
        (self.root / "docs" / "guide.md").write_text(
            "# Guide\n\n"
            'Quote `<div id="ghost"></div>` as an example.\n\n'
            '<div id="real"></div>\n\n'
            "## Using `foo` bar\n",
            encoding="utf-8")

    def test_inline_code_anchor_does_not_resolve_a_link(self):
        (self.root / "README.md").write_text(
            "# Title\n\n[bad](docs/guide.md#ghost)\n", encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("Broken anchor in README.md: docs/guide.md#ghost",
                      errors[0])

    def test_real_anchor_and_code_heading_still_resolve(self):
        (self.root / "README.md").write_text(
            "# Title\n\n[html](docs/guide.md#real)\n"
            "[heading](docs/guide.md#using-foo-bar)\n",
            encoding="utf-8")
        self.assertEqual(self.checker.check_markdown_links(), [])


if __name__ == "__main__":
    unittest.main()
