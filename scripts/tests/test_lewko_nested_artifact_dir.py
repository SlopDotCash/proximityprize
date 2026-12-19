#!/usr/bin/env python3
"""A nested Lewko module's artifact directory is created with its parents.

Dependencies compile depth-first, but nothing compiles the intermediate
modules of a nested name first: ``MathCollab.A.B`` can be reached before
any module creates ``lib/MathCollab/A``. Creating only the leaf directory
then raised ``FileNotFoundError`` and the verifier died before compiling
the module it had just fetched.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_nested", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoNestedArtifactDirTests(unittest.TestCase):
    def test_nested_module_artifact_dir_is_created(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "lib"
            output.mkdir()
            artifact = verify.artifact_for(output, "MathCollab.A.B")
            self.assertEqual(artifact, output / "MathCollab" / "A" / "B.olean")
            self.assertTrue(artifact.parent.is_dir())

    def test_shallow_and_quoted_module_artifact_dirs(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "lib"
            output.mkdir()
            self.assertEqual(
                verify.artifact_for(output, "MathCollab.IncidenceSharper"),
                output / "MathCollab" / "IncidenceSharper.olean",
            )
            self.assertEqual(
                verify.artifact_for(output, "MathCollab.«Foo-Bar».Baz"),
                output / "MathCollab" / "Foo-Bar" / "Baz.olean",
            )
            self.assertTrue((output / "MathCollab" / "Foo-Bar").is_dir())


if __name__ == "__main__":
    unittest.main()
