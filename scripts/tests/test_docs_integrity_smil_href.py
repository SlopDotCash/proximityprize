"""SVG SMIL href destinations must resolve like use ones.

``<animate>``/``<set>``/``<animateMotion>``/``<animateTransform>``/
``<animateColor>`` target an element by ``href``/``xlink:href``,
which may name an external file, but those destinations were
not checked, so a broken local file passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySmilHrefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_smil_href",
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
        for name in ("guide.md", "anim.svg"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_smil_href_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<svg><animate href="missing-anim.svg#r"/>'
            '<set xlink:href="missing-set.svg#r"/>'
            '<animateMotion href="missing-motion.svg#p"/></svg>\n')
        self.assertEqual(len(errors), 3)
        self.assertIn("missing-anim.svg", errors[0])

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<svg><animate href="anim.svg#r"/>'
            '<animateTransform xlink:href="https://example.com/a.svg#r"/>'
            '<animateColor data-href="missing.svg"/>'
            '<set href="anim.svg#r" href="missing.svg#r"/></svg>\n'), [])


if __name__ == "__main__":
    unittest.main()
