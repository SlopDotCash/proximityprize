"""SMIL media/anchor destinations must resolve like img/a ones.

SMIL ``<ref>``/``<animation>``/``<text>``/``<textstream>`` load
content by ``src`` and ``<anchor>`` links by ``href``, but those
destinations were not checked, so a broken local file passed."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySmilMediaTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_smil_media",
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

    def test_broken_smil_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<anchor href="missing.md"/>'
            '<animation src="missing.swf"/><ref src="missing.bin"/>'
            '<text src="missing.txt"/>'
            '<textstream src="missing.rtx"/>\n')
        self.assertEqual(len(errors), 5)
        for name in ("missing.md", "missing.swf", "missing.bin",
                     "missing.txt", "missing.rtx"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<anchor href="guide.md"/>'
            '<animation src="ok.swf"/><ref src="ok.bin"/>'
            '<text src="ok.txt"/><textstream src="ok.rtx"/>'
            '<ref src="https://example.com/x.bin"/>'
            '<ref data-src="missing.bin"/>'
            '<ref src="ok.bin" src="missing.bin"/>\n'), [])


if __name__ == "__main__":
    unittest.main()
