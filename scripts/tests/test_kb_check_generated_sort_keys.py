"""The untracked declarations catalog must use write_json's key order.

check_generated refreshed declarations.json with a bare json.dumps
(insertion order: stats before files), while regenerate.py writes the
same payload through common.write_json (sort_keys=True). The two
commands therefore rewrote each other's file with pure key-order churn.
"""
import json
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class SortKeysTests(unittest.TestCase):
    def test_refreshed_declarations_are_key_sorted(self):
        declarations = {
            "stats": {"ArkLib": {"files": 1, "declarations": 2}},
            "files": {"ArkLib/A.lean": {"declarations": []}},
        }
        refreshed = {}

        def capture(path, content):
            refreshed[path] = content

        with mock.patch.object(check_generated, "build_payload",
                               return_value={"entries": {}}), \
                mock.patch.object(check_generated, "extract_citations",
                                  return_value={}), \
                mock.patch.object(check_generated, "extract_declarations",
                                  return_value=declarations), \
                mock.patch.object(check_generated, "build_report",
                                  return_value="report"), \
                mock.patch.object(check_generated, "refresh_untracked_catalog",
                                  side_effect=capture), \
                mock.patch.object(check_generated, "compare_payload",
                                  return_value=[]), \
                mock.patch.object(check_generated, "compare_text",
                                  return_value=[]):
            self.assertEqual(check_generated.main([]), 0)
        content = refreshed[check_generated.DEFAULT_DECLARATIONS_JSON]
        self.assertEqual(
            content, json.dumps(declarations, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    unittest.main()
