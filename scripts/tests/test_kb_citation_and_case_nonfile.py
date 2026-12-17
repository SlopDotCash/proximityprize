#!/usr/bin/env python3
"""Capitalised `AND` joins bracket citations; non-file *.lean is skipped.

`[Smith2020, AND Jones2021]` already counted both keys (the leading
`AND` of the second segment is stripped case-insensitively), but the
bare `[Smith2020 AND Jones2021]` counted only Smith2020: the segment
split knew lowercase `and` only, so Jones2021 was swallowed as locator
text. Separately, `rglob("*.lean")` also yields directories, broken
symlinks and FIFOs with that suffix: reading one aborted the whole
citation map (or, for a FIFO, blocked it forever).
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_lean_citations as elc
from extract_lean_citations import extract_bracket_keys

KEYS = {"Smith2020", "Jones2021"}


class AndCaseCitationTests(unittest.TestCase):
    def test_capitalised_and_joins_keys(self):
        for spelling in ("[Smith2020 AND Jones2021]",
                         "[Smith2020 And Jones2021]",
                         "[Smith2020 and Jones2021]",
                         "[Smith2020, AND Jones2021]"):
            self.assertEqual(
                extract_bracket_keys(spelling, KEYS),
                {"Smith2020", "Jones2021"}, spelling)

    def test_and_inside_locator_invents_no_key(self):
        self.assertEqual(
            extract_bracket_keys("[Smith2020, Theorem AND Claim]", KEYS),
            {"Smith2020"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020 ANDREW2021]", KEYS),
            {"Smith2020"})


class NonFileLeanTests(unittest.TestCase):
    def test_non_file_lean_entries_do_not_abort_the_map(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            (root / "Dir.lean").mkdir()
            try:
                (root / "Broken.lean").symlink_to(root / "Missing.lean")
            except (OSError, NotImplementedError):
                pass
            if hasattr(os, "mkfifo"):
                os.mkfifo(root / "Pipe.lean")
            (root / "Foo.lean").write_text(
                "-- [Smith2020 AND Jones2021]\n", encoding="utf-8")
            payload = elc.extract_citations(
                root, ["Smith2020", "Jones2021"])
        self.assertEqual(
            payload["files"],
            {"ArkLib/Foo.lean": ["Jones2021", "Smith2020"]})
        self.assertEqual(payload["counts"]["files_with_citations"], 1)


if __name__ == "__main__":
    unittest.main()
