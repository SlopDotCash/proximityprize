"""External-link tests for ``check-docs-integrity.py``.

Only destinations containing ``://`` plus ``mailto:``/``data:`` counted as
external, so valid Markdown links such as ``[call](tel:+123)``,
``[id](urn:isbn:123)`` and the protocol-relative
``[mirror](//example.com/x.md)`` were resolved as repository paths and
reported broken.  Any URI scheme (and ``//host``) is external; a colon
after a slash is still a local path and must keep being checked.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityExternalLinkTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_external",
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
        (self.root / "CONTRIBUTING.md").write_text("# Contributing\n", encoding="utf-8")
        (self.root / "scripts" / "README.md").write_text("# Scripts\n", encoding="utf-8")

    def test_scheme_and_protocol_relative_links_are_external(self):
        (self.root / "README.md").write_text(
            "# Title\n\n"
            "[web](https://example.com/x.md)\n"
            "[mail](mailto:someone@example.com)\n"
            "[call](tel:+123456)\n"
            "[id](urn:isbn:9780000000000)\n"
            "[mirror](//example.com/x.md)\n"
            "[file](docs/guide.md)\n",
            encoding="utf-8")
        (self.root / "docs" / "guide.md").write_text("# Guide\n", encoding="utf-8")
        self.assertEqual(self.checker.check_markdown_links(), [])

    def test_colon_in_local_path_is_still_checked(self):
        (self.root / "README.md").write_text(
            "# Title\n\n[local](docs/a:b.md)\n", encoding="utf-8")
        errors = self.checker.check_markdown_links()
        self.assertEqual(len(errors), 1)
        self.assertIn("docs/a:b.md", errors[0])


if __name__ == "__main__":
    unittest.main()
