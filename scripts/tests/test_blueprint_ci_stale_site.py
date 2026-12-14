"""A failed render must not leave a stale publishable site behind."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "blueprint_ci", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class BlueprintStaleSiteTests(unittest.TestCase):
    def test_failed_render_drops_stale_site_outputs(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)
            site = project / "build/site"
            (site / "blueprint").mkdir(parents=True)
            (site / "blueprint.pdf").write_text("stale pdf")
            (site / "blueprint/index.html").write_text("<html>stale</html>")

            def run(command, cwd, check):
                raise blueprint_ci.subprocess.CalledProcessError(1, command)

            with self.assertRaises(blueprint_ci.subprocess.CalledProcessError):
                blueprint_ci.render_blueprint(project, run=run)
            self.assertFalse((site / "blueprint.pdf").exists())
            self.assertFalse((site / "blueprint").exists())

    def test_fresh_render_still_publishes_site(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)
            site = project / "build/site"
            (site / "blueprint").mkdir(parents=True)
            (site / "blueprint.pdf").write_text("stale pdf")
            (site / "blueprint/index.html").write_text("<html>stale</html>")

            def run(command, cwd, check):
                if command[0] == "latexmk":
                    (source.parent / "print/print.pdf").write_text("fresh pdf")
                else:
                    (source.parent / "web/index.html").write_text("<html>fresh</html>")
                    (source.parent / "lean_decls").write_text("Nat.add")

            blueprint_ci.render_blueprint(project, run=run)
            self.assertEqual((site / "blueprint.pdf").read_text(), "fresh pdf")
            self.assertEqual(
                (site / "blueprint/index.html").read_text(), "<html>fresh</html>")


if __name__ == "__main__":
    unittest.main()
