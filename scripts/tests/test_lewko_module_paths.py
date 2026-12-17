#!/usr/bin/env python3
"""The Lewko verifier must map a module to its own source and artifact files.

A guillemet-quoted component may contain a dot: ``MathCollab.«Foo.Bar»``
is the module in ``MathCollab/Foo.Bar.lean`` (the convention
``scripts/module_times.py`` documents for ``ArkLib.«Foo.Bar»``). Building
the path with ``Path.with_suffix(".lean")`` replaced the ``.Bar`` tail
instead of appending, so the verifier read and compiled
``MathCollab/Foo.lean`` -- a different module -- and counted it as the
imported one.
"""
import importlib.util
from pathlib import Path
import sys
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_paths", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoModulePathTests(unittest.TestCase):
    def test_dotted_quoted_component_keeps_its_dot(self):
        self.assertEqual(
            verify.module_file("MathCollab.«Foo.Bar»", ".lean"),
            Path("MathCollab", "Foo.Bar.lean"),
        )
        self.assertEqual(
            verify.module_file("MathCollab.«Foo.Bar»", ".olean"),
            Path("MathCollab", "Foo.Bar.olean"),
        )

    def test_plain_and_hyphenated_components_are_unchanged(self):
        self.assertEqual(
            verify.module_file("MathCollab.IncidenceSharper", ".lean"),
            Path("MathCollab", "IncidenceSharper.lean"),
        )
        self.assertEqual(
            verify.module_file("MathCollab.«Foo-Bar»", ".olean"),
            Path("MathCollab", "Foo-Bar.olean"),
        )
        self.assertEqual(
            verify.module_file("MathCollab.A.B", ".olean"),
            Path("MathCollab", "A", "B.olean"),
        )


if __name__ == "__main__":
    unittest.main()
