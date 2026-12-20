"""Portal/fencedframe src destinations must resolve like iframe ones.

``<portal>`` and ``<fencedframe>`` embed a browsing context by
``src``, but those destinations were not checked, so a broken
local file passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityPortalFencedframeTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_portal_fencedframe",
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
        errors = self.errors_for('# Title\n\n<portal src="missing.html"></portal><fencedframe src="missing2.html"></fencedframe>\n')
        self.assertEqual(len(errors), 2)
        self.assertTrue(any('missing.html' in e for e in errors))
        self.assertTrue(any('missing2.html' in e for e in errors))

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for('# Title\n\n<portal src="ok.html"></portal><fencedframe src="https://example.com/x.html"></fencedframe><portal data-src="missing.html"></portal><portal src="ok.html" src="missing.html"></portal>\n'), [])


if __name__ == "__main__":
    unittest.main()
