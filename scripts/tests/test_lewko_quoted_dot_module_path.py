"""Quoted module components containing a dot in the Lewko verifier.

``MathCollab.«Foo.Bar»`` is one component, ``Foo.Bar``, so its source is
``MathCollab/Foo.Bar.lean``. Deriving that path with
``Path.with_suffix(".lean")`` replaced the component's own dot tail and
pointed the verifier at ``MathCollab/Foo.lean`` instead -- compiling a
different module, or failing on a file that was never imported -- and
the artifact path lost the tail the same way.
"""
import importlib.util
from pathlib import Path
import sys
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoQuotedDotModulePathTests(unittest.TestCase):
    def test_quoted_dot_component_keeps_its_tail(self):
        self.assertEqual(
            verify.mathcollab_imports("import MathCollab.«Foo.Bar»\n"),
            ["MathCollab.«Foo.Bar»"],
        )
        self.assertEqual(
            verify.module_path("MathCollab.«Foo.Bar»", ".lean"),
            Path("MathCollab/Foo.Bar.lean"),
        )
        self.assertEqual(
            verify.module_path("MathCollab.«Foo.Bar»", ".olean"),
            Path("MathCollab/Foo.Bar.olean"),
        )

    def test_plain_and_hyphenated_components_are_unchanged(self):
        self.assertEqual(
            verify.module_path("MathCollab.IncidenceSharper", ".lean"),
            Path("MathCollab/IncidenceSharper.lean"),
        )
        self.assertEqual(
            verify.module_path("MathCollab.«Foo-Bar»", ".olean"),
            Path("MathCollab/Foo-Bar.olean"),
        )


if __name__ == "__main__":
    unittest.main()
