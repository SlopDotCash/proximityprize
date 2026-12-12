#!/usr/bin/env python3
"""A dedup --out that cannot be written must refuse cleanly.

``main`` guarded ``--out`` over its input and wrapped catalog loading
in a clean ``SystemExit``, but the final ``mkdir``/``write_text`` was
bare: ``--out <existing directory>`` (or a path under a regular file)
dumped an ``IsADirectoryError``/``NotADirectoryError`` traceback after
the whole report had been built.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates


class DedupOutDirectoryTests(unittest.TestCase):
    def run_main(self, source, output):
        argv = ["find_dedup_candidates.py", "--in", str(source),
                "--out", str(output)]
        with mock.patch.object(sys, "argv", argv):
            return find_dedup_candidates.main()

    def test_out_directory_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "decls.json"
            source.write_text(json.dumps({"files": {}, "stats": {}}),
                              encoding="utf-8")
            output = root / "report"
            output.mkdir()
            with self.assertRaises(SystemExit) as caught:
                self.run_main(source, output)
            self.assertIn(str(output), str(caught.exception))

    def test_source_aliases_and_loops_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "decls.json"
            source.write_text(json.dumps({"files": {}, "stats": {}}), encoding="utf-8")
            lean = root / "Model.lean"
            lean.write_text("def x := 1", encoding="utf-8")
            link = root / "report.md"
            link.symlink_to(lean)
            alias = root / "alias.md"
            alias.hardlink_to(lean)
            loop = root / "loop"
            loop.symlink_to(loop)
            for path in (link, alias, loop, lean):
                with self.subTest(path=path), self.assertRaises(SystemExit):
                    self.run_main(source, path)
            self.assertEqual(lean.read_text(encoding="utf-8"), "def x := 1")

    def test_out_under_regular_file_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "decls.json"
            source.write_text(json.dumps({"files": {}, "stats": {}}),
                              encoding="utf-8")
            blocker = root / "blocker"
            blocker.write_text("x", encoding="utf-8")
            with self.assertRaises(SystemExit):
                self.run_main(source, blocker / "report.md")


if __name__ == "__main__":
    unittest.main()
