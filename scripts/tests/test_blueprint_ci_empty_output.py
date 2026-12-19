"""A zero-byte blueprint PDF or index page is not a rendered output.

``render_blueprint`` dropped stale outputs so an earlier render could
not pass for this one, but its post-render checks were existence-only:
a tool exiting 0 after truncating ``print/print.pdf`` or
``web/index.html`` to zero bytes published a blank PDF/home page.
Staging likewise copied a zero-byte ``build/site/blueprint.pdf``.
"""
import importlib.util
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "blueprint_ci", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class BlueprintEmptyOutputTests(unittest.TestCase):
    def render(self, directory, pdf, index):
        project = Path(directory) / "project"
        source = project / "website/blueprint/src"
        source.mkdir(parents=True)
        (project / "website/blueprint/print").mkdir()

        def run(command, cwd, check):
            if command[0] == "latexmk":
                (source.parent / "print/print.pdf").write_text(pdf)
            else:
                (source.parent / "web/index.html").write_text(index)
                (source.parent / "lean_decls").write_text("Nat.add")

        return project, lambda: blueprint_ci.render_blueprint(project, run=run)

    def test_empty_pdf_does_not_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            project, render = self.render(directory, pdf="", index="<html></html>")
            with self.assertRaisesRegex(
                    ValueError,
                    "Empty generated output: website/blueprint/print/print.pdf"):
                render()
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_empty_index_does_not_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            project, render = self.render(directory, pdf="%PDF", index="")
            with self.assertRaisesRegex(
                    ValueError,
                    "Empty generated output: website/blueprint/web/index.html"):
                render()
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_nonempty_outputs_still_render(self):
        with tempfile.TemporaryDirectory() as directory:
            project, render = self.render(
                directory, pdf="%PDF", index="<html></html>")
            render()
            self.assertEqual(
                (project / "build/site/blueprint.pdf").read_text(), "%PDF")

    def test_empty_pdf_is_not_staged(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory) / "project"
            (project / "website/blueprint").mkdir(parents=True)
            (project / "website/blueprint/lean_decls").write_text("Nat.add")
            (project / "build/site/blueprint").mkdir(parents=True)
            (project / "build/site/blueprint.pdf").write_text("")
            (project / "build/site/blueprint/index.html").write_text("<html/>")
            with self.assertRaisesRegex(
                    ValueError,
                    "Empty generated output: build/site/blueprint.pdf"):
                blueprint_ci.stage_artifact(
                    project, Path(directory) / "artifact")


if __name__ == "__main__":
    unittest.main()
