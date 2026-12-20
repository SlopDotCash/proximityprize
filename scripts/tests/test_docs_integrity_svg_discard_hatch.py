"""SVG discard/hatch/meshGradient hrefs must resolve like use ones.

``<discard>``, ``<hatch>`` and ``<meshGradient>`` reference an
external file by ``href``/``xlink:href`` like ``<use>``, but
those destinations were not checked, so a broken local file
passed the gate."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegritySvgDiscardHatchTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_svg_discard_hatch",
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
        for name in ("guide.md", "paint.svg"):
            (self.root / name).write_text("x\n", encoding="utf-8")

    def errors_for(self, body):
        (self.root / "README.md").write_text(body, encoding="utf-8")
        return self.checker.check_markdown_links()

    def test_broken_discard_hatch_mesh_href_is_checked(self):
        errors = self.errors_for(
            '# Title\n\n<svg><discard href="missing-discard.svg#r"/>'
            '<hatch xlink:href="missing-hatch.svg#h"/>'
            '<meshGradient href="missing-mesh.svg#g"/></svg>\n')
        self.assertEqual(len(errors), 3)
        self.assertIn("missing-discard.svg", errors[0])

    def test_valid_external_and_inert_pass(self):
        self.assertEqual(self.errors_for(
            '# Title\n\n<svg><discard href="paint.svg#r"/>'
            '<hatch href="https://example.com/h.svg#h"/>'
            '<meshGradient data-href="missing.svg"/>'
            '<hatch href="paint.svg#h" href="missing.svg#h"/></svg>\n'), [])


if __name__ == "__main__":
    unittest.main()
