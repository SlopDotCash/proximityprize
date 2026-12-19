"""Preload `imagesrcset` destinations in docs must resolve like links.

Only `href` was checked on `<link>`, so a responsive-image preload
naming a missing local file passed the gate although the browser
fetches exactly those candidates, just as it does for `<img srcset>`.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityImageSrcsetTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_imagesrcset",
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
        (self.root / "hero.png").write_text("asset\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_imagesrcset_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<link rel="preload" as="image" '
            'imagesrcset="missing-a.png 1x, '
            'https://example.com/hero.png 2x, missing-b.png 480w">\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-a.png", "missing-b.png"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_imagesrcset_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<link rel="preload" as="image" '
            'imagesrcset="hero.png 1x, https://example.com/hero.png 2x">\n'
            '<div imagesrcset="missing.png"></div>\n'), [])


if __name__ == "__main__":
    unittest.main()
