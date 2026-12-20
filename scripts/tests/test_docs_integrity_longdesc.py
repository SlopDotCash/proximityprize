"""Longdesc destinations in docs must resolve like src destinations.

``<img src>`` and ``<iframe src>`` were checked, but their legacy
``longdesc`` attribute -- the URL of the long description document --
was not, so a broken longdesc destination in a maintained document
passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityLongdescTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_longdesc",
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
        (self.root / "desc.html").write_text("desc\n", encoding="utf-8")
        (self.root / "pic.png").write_text("png\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_longdesc_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<img src="pic.png" '
            'longdesc="missing-img-desc.html">\n'
            '<iframe src="desc.html" '
            'longdesc="missing-frame-desc.html"></iframe>\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-img-desc.html", "missing-frame-desc.html"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_longdesc_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<img src="pic.png" longdesc="desc.html">\n'
            '<iframe src="desc.html" '
            'longdesc="https://example.com/desc.html"></iframe>\n'
            '<img src="pic.png" data-longdesc="missing-desc.html">\n'
            '<img src="pic.png" longdesc="desc.html" '
            'longdesc="missing-desc.html">\n'), [])


if __name__ == "__main__":
    unittest.main()
