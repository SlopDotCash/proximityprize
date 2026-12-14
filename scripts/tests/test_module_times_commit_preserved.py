"""An update without --commit must keep the cached table's commit.

``--commit`` is optional, but ``update_table`` wrote the argument
verbatim, so an update that omitted it erased the commit the cached
modules were measured at and the report lost its provenance link
even though most entries still came from that commit's build.
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times  # noqa: E402


class CommitPreservedTests(unittest.TestCase):
    def test_update_without_commit_keeps_cached_commit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            table = {"schema_version": 1, "commit": "a" * 40, "modules": {}}
            updated = module_times.update_table(table, {}, None, root)
            self.assertEqual(updated["commit"], "a" * 40)

    def test_update_with_commit_replaces_cached_commit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            table = {"schema_version": 1, "commit": "a" * 40, "modules": {}}
            updated = module_times.update_table(table, {}, "b" * 40, root)
            self.assertEqual(updated["commit"], "b" * 40)

    def test_update_without_any_commit_stays_none(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            table = module_times.empty_table()
            updated = module_times.update_table(table, {}, None, root)
            self.assertIsNone(updated["commit"])


if __name__ == "__main__":
    unittest.main()
