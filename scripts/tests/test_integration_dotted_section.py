#!/usr/bin/env python3
"""A dotted section name opens nested scopes closed one component at a time.

Lean accepts `section Bar.Baz` inside `namespace Foo`, closed by
`end Baz` then `end Bar` (verified with the repo toolchain). The
extractor pushed one scope labelled `Bar.Baz`, so strict parsing rejected
the valid `end Baz` as unmatched, and the public-declaration audit's
visibility stack never popped the section, leaking its visibility frame
into the declarations that follow.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "integration"))
import audit_public_declarations as audit
import extract_downstream_extensions as extractor

SOURCE = ("namespace Foo\nsection Bar.Baz\ndef x := 1\nend Baz\n"
          "def y := 2\nend Bar\ndef z := 3\nend Foo\n")


class DottedSectionTests(unittest.TestCase):
    def test_extractor_accepts_per_component_close(self):
        names = [c.full_name for c in extractor.parse_commands(SOURCE)
                 if c.kind in extractor.DECL_KINDS]
        self.assertEqual(names, ["Foo.x", "Foo.y", "Foo.z"])

    def test_extractor_accepts_full_name_close(self):
        source = ("namespace Foo\nsection Bar.Baz\ndef x := 1\n"
                  "end Bar.Baz\ndef y := 2\nend Foo\n")
        names = [c.full_name for c in extractor.parse_commands(source)
                 if c.kind in extractor.DECL_KINDS]
        self.assertEqual(names, ["Foo.x", "Foo.y"])

    def test_audit_visibility_pops_per_component(self):
        # A public dotted section must stop publishing declarations once
        # both components are closed; with one `Bar.Baz` frame the
        # `end Baz` / `end Bar` pair matched nothing and `y` leaked out
        # as public in a module-default-private file.
        source = ("module\nnamespace Foo\npublic section Bar.Baz\n"
                  "def x := 1\nend Baz\nend Bar\ndef y := 2\nend Foo\n")
        self.assertEqual(
            [r["name"] for r in audit.public_declarations(source)], ["Foo.x"])


if __name__ == "__main__":
    unittest.main()
