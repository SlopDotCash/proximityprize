
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_dcterms_relation",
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
        for name in ("guide.md", "card.png", "author.html"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_destinations_are_checked(self):
        errors = self.errors_for('# Title\\n\\n<meta name="DCTERMS.isPartOf" scheme="URI" content="missing.html"><meta name="DCTERMS.source" scheme="URI" content="also-missing.html">\\n')
        self.assertEqual(len(errors), 2)
        for name in ('missing.html', 'also-missing.html'):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for('# Title\\n\\n<meta name="DCTERMS.relation" scheme="URI" content="guide.md"><meta name="DCTERMS.conformsTo" scheme="URI" content="https://example.com/guide"><meta name="DCTERMS.isPartOf" content="missing.html"><meta name="DCTERMS.title" scheme="URI" content="missing.html">\\n'), [])


if __name__ == "__main__":
    unittest.main()
