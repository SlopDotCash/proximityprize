"""SVG <image src> destinations must resolve like href ones.

``<image href>`` and ``<image xlink:href>`` were checked, but the
SVG2 ``<image src>`` spelling, which loads the same external file,
was not, so a broken local destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityImageSrcTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_image_src",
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
        for name in ("guide.md", "app.css", "diagram.png", "card.png"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()


    def test_broken_image_src_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<svg><image src="missing.png"/></svg>\n')
        self.assertEqual(len(errors), 1)
        self.assertIn("missing.png", errors[0])

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<svg><image src="diagram.png"/>'
            '<image href="diagram.png"/>'
            '<image src="https://example.com/x.png"/>'
            '<image data-src="missing.png"/>'
            '<image src="diagram.png" src="missing.png"/></svg>\n'), [])


if __name__ == "__main__":
    unittest.main()
