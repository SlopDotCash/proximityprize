"""Base/manifest destinations in docs must resolve like link destinations.

``<a href>`` was checked, but ``<base href>`` (the document base URL)
and ``<html manifest>`` (the application-cache manifest) were not, so
a broken base or manifest destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityBaseManifestTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_base_manifest",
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
        (self.root / "cache.appcache").write_text("CACHE\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_base_and_manifest_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<base href="missing-base/">\n'
            '<html manifest="missing.appcache">\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-base", "missing.appcache"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<base href="docs/">\n'
            '<html manifest="cache.appcache">\n'
            '<base href="https://example.com/docs/">\n'
            '<html data-manifest="missing.appcache">\n'
            '<base href="docs/" href="missing-base/">\n'), [])


if __name__ == "__main__":
    unittest.main()
