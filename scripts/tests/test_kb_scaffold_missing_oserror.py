#!/usr/bin/env python3
"""One unwritable key must not abort scaffolding the rest.

``scaffold_missing`` skips a key whose paper/metadata path is a
symlink or non-directory squat, because aborting would leave every
later key unscaffolded on this and every rerun.  It caught only
``FileExistsError``/``NotADirectoryError``, so a plain
``PermissionError`` -- a read-only paper page or source directory in
the checkout -- escaped the loop the same way and no later key ever
scaffolded.
"""
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


class ScaffoldMissingOSErrorTests(unittest.TestCase):
    def test_permission_error_key_is_skipped_and_later_keys_scaffold(self):
        def fake_scaffold_key(key, entry, *, force=False):
            if key == "A2020":
                raise PermissionError("read-only source directory")
            return [Path(f"{key}.md")]

        entries = {"A2020": {"title": "A"}, "B2021": {"title": "B"}}
        with mock.patch.object(
                scaffold_paper, "scaffold_key", fake_scaffold_key):
            written = scaffold_paper.scaffold_missing(
                ["A2020", "B2021"], entries)
        self.assertEqual(written, [Path("B2021.md")])


if __name__ == "__main__":
    unittest.main()
