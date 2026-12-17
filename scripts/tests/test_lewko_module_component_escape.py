#!/usr/bin/env python3
"""A quoted Lewko module component must not escape the source/output trees.

A guillemet-quoted component can carry a path separator or a dot segment
(``MathCollab.«../../evil»``, ``MathCollab.«/etc/passwd»``). Joined into a
Path unchecked, it escapes the fetched external checkout and the artifact
directory -- an absolute component even discards the prefix -- so the
verifier would read and compile a file outside the pinned source and write
its olean outside the output directory.
"""
import importlib.util
from pathlib import Path
import sys
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_escape", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoModuleComponentEscapeTests(unittest.TestCase):
    def test_escaping_components_are_refused(self):
        for name in (
            "MathCollab.«../../evil»",
            "MathCollab.«/etc/passwd»",
            "MathCollab.«..»",
            "MathCollab.«.»",
            "MathCollab.«»",
            "MathCollab.«a/b»",
        ):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    verify.module_components(name)

    def test_plain_and_quoted_components_are_unchanged(self):
        self.assertEqual(
            verify.module_components("MathCollab.IncidenceSharper"),
            ["MathCollab", "IncidenceSharper"],
        )
        self.assertEqual(
            verify.module_components("MathCollab.«Foo-Bar»"),
            ["MathCollab", "Foo-Bar"],
        )
        self.assertEqual(
            verify.module_components("MathCollab.«Foo.Bar»"),
            ["MathCollab", "Foo.Bar"],
        )


if __name__ == "__main__":
    unittest.main()
