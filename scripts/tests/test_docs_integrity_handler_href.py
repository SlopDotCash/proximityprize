"""SVG <handler href> destinations must resolve like script ones.

An SVG ``<handler>`` can reference an external script by
``href``/``xlink:href``, but that destination was not checked,
so a broken local script file passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityHandlerHrefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_handler_href",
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
        for name in ("guide.md", "ok.png", "ok.mac", "ok.swf", "ok.bin",
                     "ok.txt", "ok.rtx", "ok.js"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_handler_href_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<handler href="missing.js"/>'
            '<handler xlink:href="missing2.js"/>\n')
        self.assertEqual(len(errors), 2)
        self.assertTrue(any("missing.js" in e for e in errors))
        self.assertTrue(any("missing2.js" in e for e in errors))

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<handler href="ok.js"/>'
            '<handler xlink:href="https://example.com/h.js"/>'
            '<handler data-href="missing.js"/>'
            '<handler href="ok.js" href="missing.js"/>\n'), [])


if __name__ == "__main__":
    unittest.main()
