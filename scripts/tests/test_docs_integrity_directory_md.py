"""A directory named `*.md` is not a Markdown document.

It was collected as a tracked doc and reported as a "Missing
documentation file", an `ArkLib/foo.md/` directory tripped the
no-Markdown-under-ArkLib check, and a link to `docs/foo.md#anchor`
passed because the fragment check only ran for regular files.
"""
import importlib.util
import tempfile
import unittest
from pathlib import Path


class DirectoryMdTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_dir_md",
            Path(__file__).parents[1] / "check-docs-integrity.py")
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
        (self.root / "ArkLib").mkdir()
        for name in ("AGENTS.md", "README.md", "CONTRIBUTING.md",
                     "scripts/README.md"):
            (self.root / name).write_text("# Title\n", encoding="utf-8")

    def test_directory_named_md_is_not_a_missing_doc(self):
        (self.root / "docs" / "foo.md").mkdir()
        (self.root / "docs" / "foo.md" / "real.md").write_text(
            "# Real\n", encoding="utf-8")
        self.assertEqual(self.checker.check_markdown_links(), [])

    def test_directory_named_md_under_arklib_is_not_markdown(self):
        (self.root / "ArkLib" / "foo.md").mkdir()
        self.assertEqual(self.checker.check_lean_tree_markdown(), [])

    def test_missing_document_symlink_is_still_reported(self):
        link = self.root / "docs" / "missing.md"
        link.symlink_to("absent")
        errors = self.checker.check_markdown_links()
        self.assertTrue(any("docs/missing.md" in e for e in errors), errors)

    def test_anchor_into_directory_named_md_is_broken(self):
        (self.root / "docs" / "foo.md").mkdir()
        (self.root / "README.md").write_text(
            "# Title\n\n[x](docs/foo.md#anchor)\n", encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("docs/foo.md#anchor", errors[0])


if __name__ == "__main__":
    unittest.main()
