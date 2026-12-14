"""Badge-link tests for ``check-docs-integrity.py``.

A badge nests an image link inside a link: ``[![alt](img)](target)``.
The old one-level regex could not cross the inner ``](``, so only the
image destination was checked and a broken outer target -- the one
readers actually follow -- passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityBadgeLinkTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_badge",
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
        (self.root / "CONTRIBUTING.md").write_text("# Contributing\n", encoding="utf-8")
        (self.root / "scripts" / "README.md").write_text("# Scripts\n", encoding="utf-8")
        (self.root / "badge.svg").write_text("<svg/>\n", encoding="utf-8")

    def test_badge_outer_target_is_checked(self):
        (self.root / "README.md").write_text(
            "# Title\n\n[![alt](badge.svg)](missing.md)\n", encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("missing.md", errors[0])

    def test_valid_badge_and_bracketed_text_pass(self):
        (self.root / "docs" / "guide.md").write_text("# Guide\n", encoding="utf-8")
        (self.root / "README.md").write_text(
            "# Title\n\n"
            "[![alt](badge.svg)](docs/guide.md)\n"
            "[see [1]](docs/guide.md)\n"
            "plain ](not-a-link.md) text\n",
            encoding="utf-8")
        self.assertEqual(self.checker.check_markdown_links(), [])

    def test_badge_image_is_still_checked(self):
        (self.root / "docs" / "guide.md").write_text("# Guide\n", encoding="utf-8")
        (self.root / "README.md").write_text(
            "# Title\n\n[![alt](missing.svg)](docs/guide.md)\n", encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("missing.svg", errors[0])


if __name__ == "__main__":
    unittest.main()
