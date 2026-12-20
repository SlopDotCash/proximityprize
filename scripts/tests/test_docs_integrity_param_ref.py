"""<param valuetype="ref"> destinations must resolve like object data.

``<object data>`` was checked, but a ``<param>`` whose
``valuetype="ref"`` makes its ``value`` a URL was not, so a broken
local destination passed the gate. With ``valuetype="data"`` (the
default) or ``"object"`` the value is literal data / an element id
and must not be checked."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityParamRefTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_param_ref",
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
        (self.root / "movie.swf").write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_param_ref_is_checked(self):
        # value before valuetype, and upper-case REF, both count.
        errors = self.errors_for(
            '# Title\n\n<object><param name="movie" '
            'value="missing-movie.swf" valuetype="ref"/>'
            '<param name="src" valuetype="REF" '
            'value="missing-src.swf"/></object>\n')
        self.assertEqual(len(errors), 2)
        for name in ("missing-movie.swf", "missing-src.swf"):
            self.assertTrue(any(name in e for e in errors), name)

    def test_valid_and_non_ref_param_values_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<object><param name="movie" valuetype="ref" '
            'value="movie.swf"/>'
            '<param name="quality" value="high"/>'
            '<param name="bg" valuetype="data" value="missing.swf"/>'
            '<param name="target" valuetype="object" value="missing"/>'
            '<param name="bare" valuetype/>'
            '<param name="ext" valuetype="ref" '
            'value="https://example.com/movie.swf"/></object>\n'), [])


if __name__ == "__main__":
    unittest.main()
