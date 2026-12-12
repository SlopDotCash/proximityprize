#!/usr/bin/env python3
"""Regeneration must not publish a partial set of generated KB files."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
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
            with self.assertRaises(SystemExit):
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
            with self.assertRaises(SystemExit):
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
            with self.assertRaises(SystemExit):
                regenerate.main()
        self.assert_nothing_written()

    def _mock_extractors(self) -> list:
        patchers = [
            mock.patch.object(
                regenerate, "extract_citations", return_value={"keys": []}
            ),
            mock.patch.object(regenerate, "extract_declarations", return_value={}),
            mock.patch.object(regenerate, "build_report", return_value="report"),
        ]
        for patcher in patchers:
            patcher.start()
            self.addCleanup(patcher.stop)
        return patchers

    def _fail_second_write_json(self):
        real_write_json = regenerate.write_json
        calls = {"count": 0}

        def flaky_write_json(path, payload):
            calls["count"] += 1
            if calls["count"] == 2:
                raise OSError("disk full")
            return real_write_json(path, payload)

        patcher = mock.patch.object(
            regenerate, "write_json", side_effect=flaky_write_json
        )
        patcher.start()
        self.addCleanup(patcher.stop)
        return calls

    def test_second_write_failure_leaves_previous_set_untouched(self) -> None:
        previous = {}
        for name in (
            "DEFAULT_REFERENCES_JSON",
            "DEFAULT_CITATIONS_JSON",
            "DEFAULT_DECLARATIONS_JSON",
            "DEFAULT_DEDUP_REPORT",
        ):
            content = f"previous {name}\n"
            self.paths[name].write_text(content, encoding="utf-8")
            previous[name] = content
        self._mock_extractors()
        self._fail_second_write_json()
        with self.assertRaises(SystemExit):
            regenerate.main()
        for name, content in previous.items():
            self.assertEqual(
                self.paths[name].read_text(encoding="utf-8"),
                content,
                f"{name} was replaced despite the failed write",
            )
        leftovers = [
            path.name
            for path in Path(self.tmp.name).iterdir()
            if path.name.endswith(".tmp")
        ]
        self.assertEqual(leftovers, [], "temp files were left behind")

    def test_report_dir_created_before_any_write(self) -> None:
        report = Path(self.tmp.name) / "reports" / "dedup-report.md"
        patcher = mock.patch.object(regenerate, "DEFAULT_DEDUP_REPORT", report)
        patcher.start()
        self.addCleanup(patcher.stop)
        self._mock_extractors()
        self._fail_second_write_json()
        with self.assertRaises(SystemExit):
            regenerate.main()
        self.assertTrue(report.parent.is_dir(), "report dir not created up front")
        self.assertFalse(report.exists(), "report was written despite the failure")
        self.assertFalse(
            self.paths["DEFAULT_REFERENCES_JSON"].exists(),
            "references were published despite the failed write",
        )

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


class RegenerateFailedExtractionTests(unittest.TestCase):
    def test_failed_extraction_writes_nothing(self):
        writes = []
        with mock.patch.object(regenerate, "parse_args",
                               return_value=SimpleNamespace(no_paper_stubs=True)), \
             mock.patch.object(regenerate, "build_payload",
                               return_value={"entries": {}}), \
             mock.patch.object(regenerate, "extract_citations",
                               return_value={"keys": []}), \
             mock.patch.object(regenerate, "extract_declarations",
                               side_effect=RuntimeError("boom")), \
             mock.patch.object(regenerate, "write_json",
                               side_effect=lambda path, payload: writes.append(path)):
            with self.assertRaises(RuntimeError):
                regenerate.main()
        self.assertEqual(writes, [])


if __name__ == "__main__":
    unittest.main()
