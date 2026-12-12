#!/usr/bin/env python3
"""A path-qualified mention references only the file at that path.

Evidence files in different trees can share a basename. The retention
inventory matched mentions by basename alone, so a document pointing at
`scripts/probes/a/foo.py` also counted as a reference to
`docs/research/sources/foo.py` — inflating the second file's reference
list and masking that nothing actually points at it. A bare filename
mention stays ambiguous and counts for every file with that name.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr

BY_NAME = {"foo.py": ["scripts/probes/a/foo.py",
                      "docs/research/sources/foo.py"]}


class PathMentionTests(unittest.TestCase):
    def test_path_qualified_mention_counts_only_that_path(self):
        self.assertEqual(
            apr.reference_targets("see scripts/probes/a/foo.py for details",
                                  BY_NAME),
            {"scripts/probes/a/foo.py"})
        self.assertEqual(
            apr.reference_targets("see `docs/research/sources/foo.py`.",
                                  BY_NAME),
            {"docs/research/sources/foo.py"})

    def test_path_mention_elsewhere_counts_for_neither(self):
        self.assertEqual(
            apr.reference_targets("see other/dir/foo.py", BY_NAME), set())

    def test_bare_filename_mention_stays_ambiguous(self):
        self.assertEqual(
            apr.reference_targets("run foo.py now", BY_NAME),
            {"scripts/probes/a/foo.py", "docs/research/sources/foo.py"})


if __name__ == "__main__":
    unittest.main()
