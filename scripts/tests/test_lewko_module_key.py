#!/usr/bin/env python3
"""Quoted and plain spellings of one Lewko module compile once.

The verifier keyed its compiled set by the raw import spelling, so
``«MathCollab».Foo`` (or ``MathCollab.«Foo»``) and ``MathCollab.Foo``
were compiled as two modules and counted twice in the linked-module
total, even though module_components maps both to the same source
and artifact paths. The deduplication key is the unquoted component
tuple; a dotted quoted component remains a different module.
"""
import importlib.util
from pathlib import Path
import sys
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_module_key", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoModuleKeyTests(unittest.TestCase):
    def test_quoted_and_plain_spellings_are_one_module(self):
        key = verify.module_key("MathCollab.Foo")
        self.assertEqual(verify.module_key("«MathCollab».Foo"), key)
        self.assertEqual(verify.module_key("MathCollab.«Foo»"), key)
        self.assertEqual(verify.module_key("«MathCollab».«Foo»"), key)

    def test_dotted_quoted_component_stays_distinct(self):
        self.assertNotEqual(
            verify.module_key("MathCollab.«Foo.Bar»"),
            verify.module_key("MathCollab.Foo.Bar"),
        )
        self.assertNotEqual(
            verify.module_key("MathCollab.«Foo-Bar»"),
            verify.module_key("MathCollab.Foo"),
        )


if __name__ == "__main__":
    unittest.main()
