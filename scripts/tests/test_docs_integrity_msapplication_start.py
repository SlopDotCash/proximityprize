
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityMsapplicationStartTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_msapplication_start",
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
        for name in ("guide.md", "paper.pdf", "favicon.ico"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_destinations_are_checked(self):
        errors = self.errors_for('# Title\n\n<meta name="msapplication-starturl" content="missing.html"><meta name="msapplication-task" content="name=Docs;action-uri=also-missing.html;icon-uri=missing.ico">\n')
        self.assertEqual(len(errors), 3)
        for name in ('missing.html', 'also-missing.html', 'missing.ico'):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for('# Title\n\n<meta name="msapplication-starturl" content="guide.md"><meta name="msapplication-task" content="name=Docs;action-uri=guide.md;icon-uri=favicon.ico"><meta name="msapplication-tooltip" content="missing.html">\n'), [])


if __name__ == "__main__":
    unittest.main()
