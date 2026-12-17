"""Regenerate regular files left at either blueprint tree location."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "blueprint_ci", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class BlueprintStaleFileTests(unittest.TestCase):
    def render(self, directory, stale):
        project = Path(directory) / "project"
        source = project / "website/blueprint/src"
        source.mkdir(parents=True)
        path = project / stale
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("stale file, not a tree")

        def run(command, cwd, check):
            if command[0] == "latexmk":
                (source.parent / "print/print.pdf").write_text("%PDF")
            else:
                (source.parent / "web/index.html").write_text("<html></html>")
                (source.parent / "lean_decls").write_text("Nat.add")

        blueprint_ci.render_blueprint(project, run=run)
        return project

    def test_stale_web_file_is_regenerated(self):
        with tempfile.TemporaryDirectory() as directory:
            project = self.render(directory, "website/blueprint/web")
            self.assertTrue((project / "build/site/blueprint/index.html").is_file())

    def test_stale_destination_file_is_replaced(self):
        with tempfile.TemporaryDirectory() as directory:
            project = self.render(directory, "build/site/blueprint")
            self.assertTrue((project / "build/site/blueprint/index.html").is_file())

    def test_linked_output_is_rejected_before_render(self):
        for stale in ("website/blueprint/web", "build/site/blueprint"):
            for kind in ("symlink", "hard link"):
                with self.subTest(path=stale, kind=kind), tempfile.TemporaryDirectory() as directory:
                    project = Path(directory) / "project"
                    (project / "website/blueprint/src").mkdir(parents=True)
                    outside = Path(directory) / "outside"
                    outside.write_text("preserve")
                    path = project / stale
                    path.parent.mkdir(parents=True, exist_ok=True)
                    if kind == "symlink":
                        path.symlink_to(outside)
                    else:
                        path.hardlink_to(outside)
                    with self.assertRaisesRegex(ValueError, kind):
                        blueprint_ci.render_blueprint(
                            project, run=lambda *a, **k: self.fail("unexpected render"))
                    self.assertTrue(path.samefile(outside))
                    self.assertEqual(outside.read_text(), "preserve")


if __name__ == "__main__":
    unittest.main()
