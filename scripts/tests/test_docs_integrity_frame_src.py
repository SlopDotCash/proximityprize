"""Frame destinations in docs must resolve like iframe destinations.

``<iframe src>`` was checked, but the legacy ``<frame src>`` spelling
loads its document the same way, so a broken frame destination in a
maintained document passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityFrameSrcTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_frame_src",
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
        (self.root / "frame.html").write_text("frame\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_frame_src_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<frameset><frame src="missing-frame.html">'
            '</frameset>\n')
        self.assertEqual(len(errors), 1)
        self.assertIn("missing-frame.html", errors[0])

    def test_valid_external_and_inert_frame_src_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<frame src="frame.html">\n'
            '<frame src="https://example.com/frame.html">\n'
            '<frame data-src="missing-frame.html">\n'
            '<frame src="frame.html" src="missing-frame.html">\n'), [])


if __name__ == "__main__":
    unittest.main()
