#!/usr/bin/env python3
"""Audit --output creates its parent directory; a directory errors cleanly.

`--output reports/inventory.json` with no reports/ directory raised
a FileNotFoundError traceback after the inventory ran, while the
other kb generators create the output parent. An --output naming
an existing directory likewise tracebacked instead of the clean
SystemExit the evidence-refusal paths use.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr


class AuditOutputParentTests(unittest.TestCase):
    def run_main(self, root, output):
        argv = ["audit_probe_retention.py", "--output", str(output)]
        stub = {"files": 0, "bytes": 0, "files_with_direct_references": 0,
                "records": []}
        with mock.patch.object(sys, "argv", argv), \
                mock.patch.object(apr, "REPO_ROOT", root), \
                mock.patch.object(apr, "inventory", return_value=stub):
            return apr.main()

    def test_missing_parent_directory_is_created(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "reports" / "inventory.json"
            self.run_main(root, output)
            self.assertTrue(output.is_file())

    def test_directory_output_is_a_clean_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "reports"
            output.mkdir()
            with self.assertRaises(SystemExit):
                self.run_main(root, output)


if __name__ == "__main__":
    unittest.main()
