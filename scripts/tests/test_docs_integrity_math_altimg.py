"""MathML <math altimg/macros> destinations must resolve like image ones.

``<math>`` names an alternative image by ``altimg`` and macro
definitions by ``macros``, but those destinations were not
checked, so a broken local file passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityMathAltimgTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_math_altimg",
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
        for name in ("guide.md", "ok.png", "ok.mac", "ok.swf", "ok.bin",
                     "ok.txt", "ok.rtx", "ok.js"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_math_altimg_and_macros_are_checked(self):
        errors = self.errors_for(
            '# Title\n\n<math altimg="missing.png"'
            ' macros="missing.mac"></math>\n')
        self.assertEqual(len(errors), 2)
        self.assertTrue(any("missing.png" in e for e in errors))
        self.assertTrue(any("missing.mac" in e for e in errors))

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<math altimg="ok.png" macros="ok.mac"></math>'
            '<math altimg="https://example.com/m.png"></math>'
            '<math data-altimg="missing.png"></math>'
            '<math altimg="ok.png" altimg="missing.png"></math>\n'), [])


if __name__ == "__main__":
    unittest.main()
