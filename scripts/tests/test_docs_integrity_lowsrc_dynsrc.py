"""Lowsrc/dynsrc destinations in docs must resolve like src destinations.

``<img src>`` and ``<input src>`` were checked, but the legacy
``lowsrc`` (low-resolution image) and ``dynsrc`` (dynamic image/video)
attributes were not, so a broken lowsrc/dynsrc destination in a
maintained document passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityLowsrcDynsrcTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_lowsrc_dynsrc",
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
        (self.root / "pic.png").write_text("png\n", encoding="utf-8")
        (self.root / "low.png").write_text("low\n", encoding="utf-8")
        (self.root / "clip.mp4").write_text("clip\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_lowsrc_dynsrc_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<img src="pic.png" lowsrc="missing-low.png" '
            'dynsrc="missing-clip.mp4">\n'
            '<input type="image" src="pic.png" '
            'dynsrc="missing-input-clip.mp4">\n')
        self.assertEqual(len(errors), 3)
        for name in ("missing-low.png", "missing-clip.mp4",
                     "missing-input-clip.mp4"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_lowsrc_dynsrc_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<img src="pic.png" lowsrc="low.png" '
            'dynsrc="clip.mp4">\n'
            '<input type="image" src="pic.png" '
            'dynsrc="https://example.com/clip.mp4">\n'
            '<img src="pic.png" data-lowsrc="missing-low.png" '
            'data-dynsrc="missing-clip.mp4">\n'
            '<img src="pic.png" lowsrc="low.png" '
            'lowsrc="missing-low.png">\n'), [])


if __name__ == "__main__":
    unittest.main()
