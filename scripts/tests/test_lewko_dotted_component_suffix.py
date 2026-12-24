"""A dotted quoted Lewko component keeps its full source/artifact name.

``MathCollab.«Foo.bar»`` is one component containing a dot, so its source
is ``MathCollab/Foo.bar.lean`` and its artifact ``Foo.bar.olean``.
``Path.with_suffix`` replaces everything after the last dot, so the
verifier looked for ``Foo.lean`` and wrote ``Foo.olean`` -- the source
and artifact of the different module ``MathCollab.Foo``, colliding with
it when both are dependencies.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_dotted", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoDottedComponentTests(unittest.TestCase):
    def test_dotted_component_artifact_keeps_the_dot(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "lib"
            output.mkdir()
            self.assertEqual(
                verify.artifact_for(output, "MathCollab.«Foo.bar»"),
                output / "MathCollab" / "Foo.bar.olean",
            )
            self.assertNotEqual(
                verify.artifact_for(output, "MathCollab.«Foo.bar»"),
                verify.artifact_for(output, "MathCollab.Foo"),
            )

    def test_plain_component_artifact_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "lib"
            output.mkdir()
            self.assertEqual(
                verify.artifact_for(output, "MathCollab.Foo"),
                output / "MathCollab" / "Foo.olean",
            )


if __name__ == "__main__":
    unittest.main()
