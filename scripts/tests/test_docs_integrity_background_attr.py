"""Background destinations in docs must resolve like img destinations.

The legacy ``background`` attribute on ``body`` and the table elements
loads its image the same way ``<img src>`` does, but it was missing
from ``HTML_URL_ATTRIBUTES``, so a broken background destination in a
maintained document passed the gate.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityBackgroundAttrTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_background_attr",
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
        (self.root / "bg.png").write_text("png\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_background_destinations_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<body background="missing-body.png">\n'
            '<table background="missing-table.png"><tbody '
            'background="missing-tbody.png"><tr '
            'background="missing-tr.png"><td '
            'background="missing-td.png">x</td><th '
            'background="missing-th.png">y</th></tr></tbody>'
            '<thead background="missing-thead.png"></thead>'
            '<tfoot background="missing-tfoot.png"></tfoot>'
            '</table>\n')
        self.assertEqual(len(errors), 8)
        for name in ("missing-body.png", "missing-table.png",
                     "missing-tbody.png", "missing-tr.png",
                     "missing-td.png", "missing-th.png",
                     "missing-thead.png", "missing-tfoot.png"):
            self.assertTrue(any(name in error for error in errors), name)

    def test_valid_external_and_inert_background_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<body background="bg.png">\n'
            '<td background="https://example.com/bg.png">x</td>\n'
            '<td data-background="missing-bg.png">x</td>\n'
            '<div background="missing-bg.png">x</div>\n'
            '<td background="bg.png" background="missing-bg.png">'
            'x</td>\n'), [])


if __name__ == "__main__":
    unittest.main()
