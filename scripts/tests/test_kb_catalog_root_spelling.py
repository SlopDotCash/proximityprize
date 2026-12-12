#!/usr/bin/env python3
"""One root under two spellings must be one stats entry, not two.

``lean_files_under`` resolves the root, but the stats key came from
the unresolved spelling: ``--root ArkLib/../ArkLib ArkLib`` produced
two stats rows for the same tree (one with the counts, one zero),
which the dedup report then renders as two roots.  The same held for
a trailing ``/.`` or a symlinked spelling outside the repo.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as ed


class CatalogRootSpellingTests(unittest.TestCase):
    def test_dotdot_spelling_shares_one_stats_entry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "sub").mkdir()
            (root / "A.lean").write_text("def foo : Nat := 1\n",
                                         encoding="utf-8")
            spelled = root / "sub" / ".."
            payload = ed.extract_declarations([spelled, root])
            self.assertEqual(len(payload["stats"]), 1, payload["stats"])
            only = next(iter(payload["stats"].values()))
            self.assertEqual(only, {"files": 1, "declarations": 1})
            self.assertEqual(len(payload["files"]), 1)

    def test_root_alias_but_distinct_module_filenames(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            root = base / "src"
            root.mkdir()
            (root / "Foo.lean").write_text("def foo := 1\n", encoding="utf-8")
            (root / "Bar.lean").symlink_to("Foo.lean")
            (root / "Directory.lean").mkdir()
            alias = base / "alias"
            alias.symlink_to(root, target_is_directory=True)
            payload = ed.extract_declarations([alias, root])
            self.assertEqual(len(payload["stats"]), 1, payload["stats"])
            self.assertEqual({Path(f).name for f in payload["files"]}, {"Foo.lean", "Bar.lean"})

    def test_dot_spelling_shares_one_stats_entry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "A.lean").write_text("def foo : Nat := 1\n",
                                         encoding="utf-8")
            payload = ed.extract_declarations([root / ".", root])
            self.assertEqual(len(payload["stats"]), 1, payload["stats"])


if __name__ == "__main__":
    unittest.main()
