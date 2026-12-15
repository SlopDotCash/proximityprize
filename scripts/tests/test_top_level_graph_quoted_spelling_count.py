"""The top-level graph must count one module once, however it is quoted.

``category_of`` files ``«ArkLib».«Data».«Foo»`` and ``ArkLib.Data.Foo``
under the same category, but the category sets stored the raw ids, so
the same module appearing under both spellings (as a node and as an
edge endpoint, say) counted twice in the DOT label. A dotted quoted
component is a different module and must still count separately.
"""

import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_top_level_graph as gtlg


class TopLevelGraphQuotedSpellingCountTests(unittest.TestCase):
    def test_quoted_and_plain_spellings_count_once(self):
        data = {
            "nodes": [
                {"id": "ArkLib.Data.Foo"},
                {"id": "«ArkLib».«Data».«Foo»"},
                {"id": "ArkLib.Data.Bar"},
                {"id": "ArkLib.«Data.Science».Foo"},
                {"id": "ArkLib.Data.Science.Foo"},
            ],
            "edges": [
                # The same module again, quoted, as an edge endpoint.
                {"source": "«ArkLib».Data.«Bar»",
                 "target": "ArkLib.Other.Baz"},
            ],
        }
        with tempfile.TemporaryDirectory() as tmp:
            json_file = Path(tmp) / "graph.json"
            dot_file = Path(tmp) / "top_level.dot"
            json_file.write_text(json.dumps(data), encoding="utf-8")
            gtlg.generate_top_level_graph(str(json_file), str(dot_file))
            text = dot_file.read_text(encoding="utf-8")
        # Data holds Foo, Bar, and the nested Science.Foo: three modules,
        # not five for the quoted respellings of Foo and Bar.
        self.assertIn('"Data" [label="Data\\n(3 modules)"', text)
        # The dotted quoted category is its own module, counted apart.
        self.assertIn('"«Data.Science»" '
                      '[label="«Data.Science»\\n(1 modules)"', text)
        self.assertIn('"Other" [label="Other\\n(1 modules)"', text)

    def test_canonical_module_id(self):
        self.assertEqual(
            gtlg.canonical_module_id("«ArkLib».«Data».«Foo»"),
            "ArkLib.Data.Foo")
        self.assertEqual(
            gtlg.canonical_module_id("ArkLib.«Data.Science».Foo"),
            "ArkLib.«Data.Science».Foo")
        self.assertEqual(
            gtlg.canonical_module_id("ArkLib.«Data Science».Foo"),
            "ArkLib.«Data Science».Foo")


if __name__ == "__main__":
    unittest.main()
