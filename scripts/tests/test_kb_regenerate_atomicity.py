#!/usr/bin/env python3
"""Regeneration must not publish a partial set of generated KB files."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

KB_DIR = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB_DIR))

import regenerate  # noqa: E402


class RegenerateAtomicityTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = Path(self.tmp.name)
        self.paths = {
            "REPO_ROOT": root,
            "DEFAULT_BIB_PATH": root / "references.bib",
            "DEFAULT_REFERENCES_JSON": root / "references.json",
            "DEFAULT_CITATIONS_JSON": root / "lean-citations.json",
            "DEFAULT_DECLARATIONS_JSON": root / "declarations.json",
            "DEFAULT_DEDUP_REPORT": root / "dedup-report.md",
            "DEFAULT_LEAN_ROOTS": [root],
        }
        for name, value in self.paths.items():
            patcher = mock.patch.object(regenerate, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        args = mock.patch.object(
            regenerate,
            "parse_args",
            return_value=argparse.Namespace(no_paper_stubs=True),
        )
        args.start()
        self.addCleanup(args.stop)
        payload = mock.patch.object(
            regenerate,
            "build_payload",
            return_value={"entries": {"paper": {}}},
        )
        payload.start()
        self.addCleanup(payload.stop)

    def assert_nothing_written(self) -> None:
        for name in (
            "DEFAULT_REFERENCES_JSON",
            "DEFAULT_CITATIONS_JSON",
            "DEFAULT_DECLARATIONS_JSON",
            "DEFAULT_DEDUP_REPORT",
        ):
            self.assertFalse(self.paths[name].exists(), f"{name} was written")

    def test_citation_failure_writes_nothing(self) -> None:
        with mock.patch.object(
            regenerate, "extract_citations", side_effect=ValueError("bad citation")
        ):
            with self.assertRaises(ValueError):
                regenerate.main()
        self.assert_nothing_written()

    def test_declaration_failure_writes_nothing(self) -> None:
        with (
            mock.patch.object(
                regenerate, "extract_citations", return_value={"keys": []}
            ),
            mock.patch.object(
                regenerate,
                "extract_declarations",
                side_effect=ValueError("bad declaration"),
            ),
        ):
            with self.assertRaises(ValueError):
                regenerate.main()
        self.assert_nothing_written()

    def test_dedup_failure_writes_nothing(self) -> None:
        with (
            mock.patch.object(
                regenerate, "extract_citations", return_value={"keys": []}
            ),
            mock.patch.object(regenerate, "extract_declarations", return_value={}),
            mock.patch.object(
                regenerate, "build_report", side_effect=ValueError("bad report")
            ),
        ):
            with self.assertRaises(ValueError):
                regenerate.main()
        self.assert_nothing_written()

    def test_success_writes_every_generated_file(self) -> None:
        with (
            mock.patch.object(
                regenerate, "extract_citations", return_value={"keys": []}
            ),
            mock.patch.object(regenerate, "extract_declarations", return_value={}),
            mock.patch.object(regenerate, "build_report", return_value="report"),
        ):
            self.assertEqual(regenerate.main(), 0)
        for name in (
            "DEFAULT_REFERENCES_JSON",
            "DEFAULT_CITATIONS_JSON",
            "DEFAULT_DECLARATIONS_JSON",
            "DEFAULT_DEDUP_REPORT",
        ):
            self.assertTrue(self.paths[name].exists(), f"{name} was not written")


if __name__ == "__main__":
    unittest.main()
