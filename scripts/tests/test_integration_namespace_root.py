#!/usr/bin/env python3
"""`namespace _root_` is a literal namespace component, not a reset.

Lean treats the name after `namespace` literally: inside `namespace Foo`,
`namespace _root_.Bar` declares `Foo._root_.Bar.qux` (verified with the
repo toolchain: `#check` prints `Foo._root_.Bar.qux`, and `end Foo` is
rejected expecting the intervening `Foo._root_` scope), and a bare
`namespace _root_` declares `_root_.qux`. The `_root_.` escape exists only
on declaration names (`def _root_.bar`).

The extractor instead rewrote `_root_.Bar` to the root-level `Bar` (wrong
fully-qualified names, so duplicate/promotion matching compares the wrong
declaration) and crashed with IndexError on a bare `namespace _root_`;
the public-declaration audit mirrored both behaviours.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "integration"))
import audit_public_declarations as audit
import extract_downstream_extensions as extractor


class NamespaceRootTests(unittest.TestCase):
    def names(self, source):
        return [c.full_name for c in extractor.parse_commands(source)
                if c.kind in extractor.DECL_KINDS]

    def test_bare_root_namespace_does_not_crash(self):
        source = "namespace _root_\ndef qux := 2\nend _root_\n"
        self.assertEqual(self.names(source), ["_root_.qux"])
        self.assertEqual(
            [r["name"] for r in audit.public_declarations(source)],
            ["_root_.qux"])

    def test_root_component_is_literal_inside_namespace(self):
        source = ("namespace Foo\nnamespace _root_.Bar\ndef qux := 2\n"
                  "end Bar\nend _root_\ndef y := 3\nend Foo\n")
        self.assertEqual(self.names(source), ["Foo._root_.Bar.qux", "Foo.y"])
        self.assertEqual(
            [r["name"] for r in audit.public_declarations(source)],
            ["Foo._root_.Bar.qux", "Foo.y"])

    def test_declaration_root_escape_still_resets(self):
        source = "namespace Foo\ndef _root_.bar := 1\nend Foo\n"
        self.assertEqual(self.names(source), ["bar"])


if __name__ == "__main__":
    unittest.main()
