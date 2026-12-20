"""Legacy bgsound/layer/ilayer destinations must resolve like embed src.

``<embed src>`` was checked, but ``<bgsound src>`` and the
``src``/``background`` of ``<layer>``/``<ilayer>`` were not, so a
broken local destination passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityLegacyEmbedTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_legacy_embed",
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
        (self.root / "sound.wav").write_text("wav\n", encoding="utf-8")
        (self.root / "layer.html").write_text("layer\n", encoding="utf-8")
        (self.root / "bg.png").write_text("png\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_bgsound_and_layer_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<bgsound src="missing-sound.wav">\n'
            '<layer src="missing-layer.html" background="missing-bg.png">'
            '</layer>\n'
            '<ilayer src="missing-ilayer.html" '
            'background="missing-ibg.png"></ilayer>\n')
        self.assertEqual(len(errors), 5)
        for name in ("missing-sound.wav", "missing-layer.html",
                     "missing-bg.png", "missing-ilayer.html",
                     "missing-ibg.png"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<bgsound src="sound.wav">\n'
            '<layer src="layer.html" background="bg.png"></layer>\n'
            '<ilayer src="https://example.com/layer.html"></ilayer>\n'
            '<bgsound data-src="missing.wav">\n'
            '<layer src="layer.html" src="missing.html"></layer>\n'), [])


if __name__ == "__main__":
    unittest.main()
