"""MathML token href destinations must resolve like link ones.

``<mi>``/``<mn>``/``<mo>``/``<ms>``/``<mtext>`` link by ``href``
like ``<a>``, but those destinations were not checked, so a
broken local destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityMathmlHrefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_mathml_href",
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
        for name in ("guide.md", "symbol.md"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_mathml_href_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<math><mi href="missing-symbol.md">x</mi>'
            '<mn href="missing-number.md">1</mn></math>\n')
        self.assertEqual(len(errors), 2)
        self.assertIn("missing-symbol.md", errors[0])
        self.assertIn("missing-number.md", errors[1])

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<math><mi href="symbol.md">x</mi>'
            '<mo href="https://example.com/op">+</mo>'
            '<ms data-href="missing.md">s</ms>'
            '<mtext href="guide.md" href="missing.md">t</mtext>'
            '</math>\n'), [])


if __name__ == "__main__":
    unittest.main()
