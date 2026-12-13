"""CommonMark unescapes ASCII punctuation before URL parsing."""
import importlib.util
from pathlib import Path
import string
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

    def test_unescape_ascii_punctuation_once(self):
        for char in string.punctuation:
            with self.subTest(char=char):
                self.assertEqual(
                    self.checker.link_destination("docs/file\\" + char + "x.md"),
                    "docs/file" + char + "x.md")
        self.assertEqual(self.checker.link_destination(r"docs/file\\_x.md"),
                         r"docs/file\_x.md")
        self.assertEqual(self.checker.link_destination(r"docs/file\x.md"),
                         r"docs/file\x.md")

    def test_escaped_punctuation_destinations_resolve(self):
        doc = self.root / "example.md"
        (self.root / "foo").mkdir()
        for name in ("foo_bar.md", "foo#bar.md", "foo?bar.md", "foo%23bar.md",
                     "foo/bar.md", "doc.md"):
            (self.root / name).write_text("# Topic\n", encoding="utf-8")
        doc.write_text(
            "[under](foo\\_bar.md)\n"
            "[hash](foo\\%23bar.md)\n"
            "[question](foo%3Fbar.md)\n"
            "[percent](foo%2523bar.md)\n"
            "[nested](foo\\%2Fbar.md)\n"
            "[fragment](doc.md\\#topic)\n"
            "[query](doc.md\\?plain=1)\n"
            "[broken](missing\\_x.md)\n",
            encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files",
                          return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing\\_x.md"])

    def test_literal_filenames_cannot_mask_broken_urls(self):
        doc = self.root / "example.md"
        for name in ("decoy#missing.md", "decoy?x.md", "decoy%23bar.md",
                     "doc.md", "doc.md#absent"):
            (self.root / name).write_text("", encoding="utf-8")
        targets = [r"decoy\#missing.md", r"decoy\?x.md", r"decoy\%23bar.md"]
        doc.write_text("".join(f"[x]({target})\n" for target in targets)
                       + "[x](doc.md\\#absent)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files",
                          return_value=[doc]):
            errors = self.checker.check_markdown_links()
        self.assertEqual(errors[:-1],
                         [f"Broken link in example.md: {t}" for t in targets])
        self.assertTrue(errors[-1].startswith(
            r"Broken anchor in example.md: doc.md\#absent"))


if __name__ == "__main__":
    unittest.main()
