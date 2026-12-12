"""check_generated infrastructure failures must exit cleanly.

A missing bibliography made `build_payload` traceback out of `main`, and
a symlinked/hard-linked untracked catalog made
`refresh_untracked_catalog`'s RuntimeError traceback, instead of a clean
non-zero exit naming the failure.
"""
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parents[1] / "kb"))
import check_generated


class IoFailureTests(unittest.TestCase):
    def test_missing_bibliography_exits_cleanly(self):
        with mock.patch.object(
                check_generated, "build_payload",
                side_effect=FileNotFoundError("references.bib")):
            self.assertEqual(check_generated.main([]), 2)

    def test_refresh_refusal_exits_cleanly(self):
        payload = {"entries": {}}
        with mock.patch.object(check_generated, "build_payload",
                               return_value=payload), \
                mock.patch.object(check_generated, "compare_payload",
                                  return_value=[]), \
                mock.patch.object(check_generated, "expected_citations",
                                  return_value={}), \
                mock.patch.object(check_generated, "extract_declarations",
                                  return_value={}), \
                mock.patch.object(check_generated, "build_report",
                                  return_value=""), \
                mock.patch.object(
                    check_generated, "refresh_untracked_catalog",
                    side_effect=RuntimeError("through symlink")):
            self.assertEqual(check_generated.main([]), 2)


if __name__ == "__main__":
    unittest.main()
