#!/usr/bin/env python3
"""The Lewko verifier must follow every module in an import list.

An import command takes a list (`import MathCollab.A MathCollab.B`); the
old regex captured only the first name and dropped guillemet-quoted
components (`MathCollab.«Foo-Bar»`) entirely, so those dependencies were
never compiled before their importer.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_list", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoImportListTests(unittest.TestCase):
    def test_every_listed_module_is_followed(self):
        source = (
            "import MathCollab.A MathCollab.B\n"
            "import MathCollab.«Foo-Bar» Mathlib.Tactic\n"
            "import\n"
            "MathCollab.C MathCollab.D\n"
            "theorem x : True := trivial\n"
        )
        self.assertEqual(
            verify.mathcollab_imports(source),
            ["MathCollab.A", "MathCollab.B", "MathCollab.«Foo-Bar»",
             "MathCollab.C", "MathCollab.D"],
        )

    def test_quoted_component_maps_to_its_file(self):
        self.assertEqual(
            verify.module_components("MathCollab.«Foo-Bar»"),
            ["MathCollab", "Foo-Bar"],
        )


if __name__ == "__main__":
    unittest.main()
