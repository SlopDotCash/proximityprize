"""Embed pluginspage/pluginurl destinations must resolve like embed src.

``<embed src>`` was checked, but ``pluginspage`` and ``pluginurl``
-- where a reader is sent to install the plugin -- were not, so a
broken local destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityEmbedPluginTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_embed_plugin",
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
        (self.root / "plugin.html").write_text("plugin\n", encoding="utf-8")
        (self.root / "install.html").write_text("install\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_pluginspage_and_pluginurl_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<embed pluginspage="missing-plugin.html">\n'
            '<embed pluginurl="missing-install.html">\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-plugin.html", "missing-install.html"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<embed pluginspage="plugin.html" pluginurl="install.html">\n'
            '<embed pluginspage="https://example.com/plugin.html">\n'
            '<embed data-pluginspage="missing.html">\n'
            '<embed pluginurl="install.html" pluginurl="missing.html">\n'), [])


if __name__ == "__main__":
    unittest.main()
