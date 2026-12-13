"""Backslash escapes in a link destination name the punctuation itself.

CommonMark lets a destination escape any ASCII punctuation, but
``link_destination`` only unescaped parentheses, so a valid link such as
``[x](foo\\_bar.md)`` was resolved to the literal ``foo\\_bar.md`` and
reported broken, and ``[x](foo\\#bar.md)`` was cut at the ``#`` into a
path plus fragment. An escaped ``%`` must stay literal too:
``foo\\%23bar.md`` names ``foo%23bar.md``, not ``foo#bar.md``.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


class DocsIntegrityEscapedDestinationTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_escaped",
            Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
        self.checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.checker)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.checker.REPO_ROOT = self.root
        self.checker.AGENTS_PATH = self.root / "AGENTS.md"
        self.checker.CLAUDE_PATH = self.root / "CLAUDE.md"

    def test_escaped_punctuation_destinations_resolve(self):
        doc = self.root / "example.md"
        for name in ("foo_bar.md", "foo#bar.md", "foo%23bar.md"):
            (self.root / name).write_text("", encoding="utf-8")
        doc.write_text(
            "[under](foo\\_bar.md)\n"
            "[hash](foo\\#bar.md)\n"
            "[percent](foo\\%23bar.md)\n"
            "[broken](missing\\_x.md)\n",
            encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files",
                          return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing\\_x.md"])


if __name__ == "__main__":
    unittest.main()
