#!/usr/bin/env python3
"""A deeply nested references export is malformed, not a traceback.

The JSON decoder raises RecursionError (not JSONDecodeError) on a
deeply nested export; `load_entries` caught only ValueError, so
scaffolding crashed instead of giving the regenerate hint every other
malformed export gets. The sibling kb loaders already refuse it.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from scaffold_paper import load_entries


class ScaffoldNestedReferencesTests(unittest.TestCase):
    def test_deeply_nested_references_export_is_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as directory:
            references = Path(directory) / "references.json"
            references.write_text("[" * 20000 + "]" * 20000, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "regenerate it with sync_from_bib"):
                load_entries(references, Path(directory) / "references.bib")


if __name__ == "__main__":
    unittest.main()
