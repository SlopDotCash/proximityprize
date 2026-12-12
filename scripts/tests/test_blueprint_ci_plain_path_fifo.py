"""A FIFO at a generated-output path itself must be refused up front.

require_plain_path rejected symlinks and hard links, and the web-tree
check rejected FIFOs inside the tree, but a FIFO sitting at a plain
output path (build/site/blueprint.pdf, website/blueprint/src/web.bbl)
is neither file nor directory, so it passed the guard and the
copyfile publishing onto it blocked opening it instead of failing.
"""
import importlib.util
import os
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "blueprint_ci_plain_path", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


@unittest.skipUnless(hasattr(os, "mkfifo"), "needs mkfifo")
class PlainPathFifoTests(unittest.TestCase):
    def test_fifo_output_path_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            (project / "build/site").mkdir(parents=True)
            os.mkfifo(project / "build/site/blueprint.pdf")
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                blueprint_ci.require_plain_path(
                    project, Path("build/site/blueprint.pdf"))

    def test_render_refuses_fifo_destination_before_running_tools(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            (project / "website/blueprint/src").mkdir(parents=True)
            (project / "build/site").mkdir(parents=True)
            os.mkfifo(project / "build/site/blueprint.pdf")
            calls = []
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                blueprint_ci.render_blueprint(
                    project, run=lambda *args, **kwargs: calls.append(args))
            self.assertEqual(calls, [])

    def test_regular_missing_and_directory_paths_still_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            (project / "build/site").mkdir(parents=True)
            (project / "build/site/blueprint.pdf").write_text("pdf")
            blueprint_ci.require_plain_path(
                project, Path("build/site/blueprint.pdf"))
            blueprint_ci.require_plain_path(project, Path("build/site"))
            blueprint_ci.require_plain_path(
                project, Path("missing/deep/output.pdf"))


if __name__ == "__main__":
    unittest.main()
