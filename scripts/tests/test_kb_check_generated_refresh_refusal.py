#!/usr/bin/env python3
"""A refused untracked-catalog refresh reports stale, not a traceback.

``refresh_untracked_catalog`` refuses symlink/hard-link targets with
``RuntimeError`` and a directory squatting on the catalog path raised
``IsADirectoryError``; ``main`` caught neither, so the freshness check
died with a traceback before reporting anything -- unlike a missing or
malformed generated file, which reports "out of date; regenerate it".
"""
import io
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class CheckGeneratedRefreshRefusalTests(unittest.TestCase):
    def test_directory_squat_is_a_named_refusal(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            catalog = root / "docs" / "kb" / "_generated" / "declarations.json"
            catalog.mkdir(parents=True)
            untracked = subprocess.CompletedProcess([], 1, b"", b"")
            with mock.patch.object(check_generated, "REPO_ROOT", root), \
                    mock.patch.object(check_generated.subprocess, "run",
                                      return_value=untracked):
                with self.assertRaises(check_generated.RefreshRefused):
                    check_generated.refresh_untracked_catalog(catalog, "{}\n")

    def test_main_reports_refusal_as_stale_and_returns_1(self):
        stdout = io.StringIO()
        with mock.patch.object(
                check_generated, "build_payload",
                return_value={"entries": {}}), \
                mock.patch.object(check_generated, "compare_payload",
                                  return_value=[]), \
                mock.patch.object(check_generated, "expected_citations",
                                  return_value={}), \
                mock.patch.object(check_generated, "extract_declarations",
                                  return_value={"files": {}, "stats": {}}), \
                mock.patch.object(check_generated, "build_report",
                                  return_value="report"), \
                mock.patch.object(
                    check_generated, "refresh_untracked_catalog",
                    side_effect=check_generated.RefreshRefused("Refusing to refresh: symlink")), \
                mock.patch.object(check_generated, "compare_text",
                                  return_value=[]), \
                redirect_stdout(stdout):
            self.assertEqual(check_generated.main([]), 1)
        self.assertIn("Refusing to refresh", stdout.getvalue())


if __name__ == "__main__":
    unittest.main()
