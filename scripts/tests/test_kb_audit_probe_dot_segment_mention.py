#!/usr/bin/env python3
"""Dot-segment spellings of an evidence path still reference it.

A mention spelled ``scripts/probes/a/../a/foo.py``,
``scripts/./probes/a/foo.py`` or with a doubled slash names the same
evidence file as the canonical path, but the variant generation only
stripped leading ``../``/``./``: internal dot segments matched
nothing, so the file was reported unreferenced.  The path-qualified
spelling must still point at that file only, not its same-basename
sibling.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr

BY_NAME = {"foo.py": ["scripts/probes/a/foo.py",
                      "scripts/probes/b/foo.py"]}


class AuditProbeDotSegmentMentionTests(unittest.TestCase):
    def test_internal_dotdot_mention_references_that_file_only(self):
        self.assertEqual(
            apr.reference_targets("see scripts/probes/a/../a/foo.py", BY_NAME),
            {"scripts/probes/a/foo.py"})

    def test_internal_dot_and_double_slash_mentions(self):
        for mention in ("scripts/./probes/a/foo.py",
                        "scripts/probes//a/foo.py",
                        "a/./foo.py"):
            with self.subTest(mention=mention):
                self.assertEqual(
                    apr.reference_targets(mention, BY_NAME),
                    {"scripts/probes/a/foo.py"})

    def test_canonical_and_bare_mentions_unchanged(self):
        self.assertEqual(
            apr.reference_targets("scripts/probes/b/foo.py", BY_NAME),
            {"scripts/probes/b/foo.py"})
        self.assertEqual(
            apr.reference_targets("foo.py", BY_NAME),
            {"scripts/probes/a/foo.py", "scripts/probes/b/foo.py"})


if __name__ == "__main__":
    unittest.main()
