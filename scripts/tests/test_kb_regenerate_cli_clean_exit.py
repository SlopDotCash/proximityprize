#!/usr/bin/env python3
"""Regenerate failures must exit cleanly, not traceback.

The payload builders raise named errors (duplicate BibTeX keys,
malformed catalog) and ``_publish_generated`` rolls back before
re-raising ``OSError`` (e.g. a directory squatting on a generated
file), but ``main`` caught none of them: the operator got a Python
traceback instead of the one-line reason, unlike the other kb CLIs.
"""
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import regenerate


class RegenerateCliCleanExitTests(unittest.TestCase):
    def run_main(self):
        with mock.patch.object(sys, "argv",
                               ["regenerate.py", "--no-paper-stubs"]):
            return regenerate.main()

    def test_duplicate_bib_keys_exit_cleanly(self):
        with mock.patch.object(
                regenerate, "build_payload",
                side_effect=ValueError("Duplicate BibTeX key(s): K")):
            with self.assertRaises(SystemExit) as caught:
                self.run_main()
            self.assertIn("Duplicate BibTeX", str(caught.exception))

    def test_publish_failure_exits_cleanly(self):
        with mock.patch.object(regenerate, "build_payload",
                               return_value={"entries": {}}), \
                mock.patch.object(regenerate, "extract_citations",
                                  return_value={"keys": {}}), \
                mock.patch.object(regenerate, "extract_declarations",
                                  return_value={"files": {}, "stats": {}}), \
                mock.patch.object(regenerate, "build_report",
                                  return_value="report"), \
                mock.patch.object(
                    regenerate, "_publish_generated",
                    side_effect=OSError("Is a directory: references.json")):
            with self.assertRaises(SystemExit) as caught:
                self.run_main()
            self.assertIn("Is a directory", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
