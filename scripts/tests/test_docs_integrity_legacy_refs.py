"""Legacy frame/isindex/menuitem/command/xml destinations must resolve.

``<img src>`` was checked, but a ``<frame longdesc>`` description, an
``<isindex action>`` search endpoint, ``<menuitem>``/``<command>``
icons and an ``<xml src>`` data island -- all URLs naming a document
or file -- were not, so a broken local destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityLegacyRefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_legacy_refs",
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
        for name in ("desc.html", "search.html", "icon.png", "data.xml"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_legacy_refs_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<frame longdesc="missing-frame-desc.html">\n'
            '<isindex action="missing-search.html">\n'
            '<menuitem icon="missing-menu.png">\n'
            '<command icon="missing-command.png">\n'
            '<xml src="missing-data.xml"></xml>\n')
        self.assertEqual(len(errors), 5)
        for name in ("missing-frame-desc.html", "missing-search.html",
                     "missing-menu.png", "missing-command.png",
                     "missing-data.xml"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<frame longdesc="desc.html">\n'
            '<isindex action="search.html">\n'
            '<menuitem icon="icon.png">\n'
            '<command icon="icon.png">\n'
            '<xml src="data.xml"></xml>\n'
            '<frame longdesc="https://example.com/desc.html">\n'
            '<menuitem data-icon="missing.png">\n'
            '<xml src="data.xml" src="missing.xml"></xml>\n'), [])


if __name__ == "__main__":
    unittest.main()
