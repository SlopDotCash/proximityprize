"""A stale print.pdf/lean_decls must not satisfy the blueprint render checks.

``render_blueprint`` already dropped a stale bibliography and web tree so an
earlier render could not pass for output this render never wrote, but it left
``print/print.pdf`` and ``lean_decls`` in place: tools exiting 0 without
writing either file passed the post-render existence checks and published the
previous render's PDF.
"""
import importlib.util
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "blueprint_ci", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class BlueprintStaleOutputTests(unittest.TestCase):
    def render_with_stale(self, directory, write_pdf, write_decls):
        project = Path(directory) / "project"
        source = project / "website/blueprint/src"
        source.mkdir(parents=True)
        (project / "website/blueprint/print").mkdir()
        (project / "website/blueprint/print/print.pdf").write_text("stale pdf")
        (project / "website/blueprint/lean_decls").write_text("stale decls")

        def run(command, cwd, check):
            if command[0] == "latexmk":
                if write_pdf:
                    (source.parent / "print/print.pdf").write_text("fresh pdf")
            else:
                (source.parent / "web/index.html").write_text("<html></html>")
                if write_decls:
                    (source.parent / "lean_decls").write_text("Nat.add")

        return project, lambda: blueprint_ci.render_blueprint(project, run=run)

    def test_stale_pdf_does_not_pass_when_latexmk_writes_none(self):
        with tempfile.TemporaryDirectory() as directory:
            project, render = self.render_with_stale(
                directory, write_pdf=False, write_decls=True)
            with self.assertRaisesRegex(
                    ValueError, "Missing generated output: website/blueprint/print/print.pdf"):
                render()
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_stale_lean_decls_does_not_pass_when_plastex_writes_none(self):
        with tempfile.TemporaryDirectory() as directory:
            project, render = self.render_with_stale(
                directory, write_pdf=True, write_decls=False)
            with self.assertRaisesRegex(
                    ValueError, "Missing generated output: website/blueprint/lean_decls"):
                render()
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_fresh_outputs_still_render(self):
        with tempfile.TemporaryDirectory() as directory:
            project, render = self.render_with_stale(
                directory, write_pdf=True, write_decls=True)
            render()
            self.assertEqual(
                (project / "build/site/blueprint.pdf").read_text(), "fresh pdf")


if __name__ == "__main__":
    unittest.main()
