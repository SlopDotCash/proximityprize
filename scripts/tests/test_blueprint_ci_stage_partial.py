"""A failed stage-artifact must not leave a partial artifact behind.

The output directory was created first and files copied into it one by
one; a copy failure left a half-staged artifact that looked like output,
and every retry then failed because the directory already existed.
"""
import importlib.util
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "blueprint_ci_stage", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class StagePartialTests(unittest.TestCase):
    def fixture(self, directory):
        project = Path(directory) / "project"
        (project / "website/blueprint").mkdir(parents=True)
        (project / "website/blueprint/lean_decls").write_text("Nat.add")
        (project / "build/site/blueprint").mkdir(parents=True)
        (project / "build/site/blueprint.pdf").write_text("pdf")
        (project / "build/site/blueprint/index.html").write_text("<html/>")
        return project, Path(directory) / "artifact"

    def test_copy_failure_removes_partial_artifact(self):
        with tempfile.TemporaryDirectory() as directory:
            project, output = self.fixture(directory)
            with patch.object(blueprint_ci.shutil, "copytree",
                              side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    blueprint_ci.stage_artifact(project, output)
            self.assertFalse(output.exists())

    def test_retry_after_failure_stages_cleanly(self):
        with tempfile.TemporaryDirectory() as directory:
            project, output = self.fixture(directory)
            with patch.object(blueprint_ci.shutil, "copytree",
                              side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    blueprint_ci.stage_artifact(project, output)
            blueprint_ci.stage_artifact(project, output)
            self.assertTrue(
                (output / "build/site/blueprint/index.html").is_file())


if __name__ == "__main__":
    unittest.main()
