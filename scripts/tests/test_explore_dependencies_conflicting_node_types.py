"""Quoted/plain spellings of one module must agree on its type.

Exact duplicate node ids are already refused as malformed, but a graph
spelling one module both ``«ArkLib».Data.Foo`` (type ``internal``) and
``ArkLib.Data.Foo`` (type ``external``) merged silently, so the info
view reported whichever spelling happened to come first.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


def load(graph):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "graph.json"
        path.write_text(json.dumps(graph), encoding="utf-8")
        return explore.load_dependencies(str(path))


class ConflictingNodeTypeTests(unittest.TestCase):
    def test_conflicting_spelling_types_are_refused(self):
        for nodes in (
            [{"id": "«ArkLib».Data.Foo", "type": "internal"},
             {"id": "ArkLib.Data.Foo", "type": "external"}],
            [{"id": "ArkLib.Data.Foo", "type": "external"},
             {"id": "«ArkLib».Data.Foo", "type": "internal"}],
        ):
            with self.assertRaisesRegex(ValueError, "malformed"):
                load({"nodes": nodes, "edges": []})

    def test_agreeing_spellings_still_merge(self):
        data = load({
            "nodes": [{"id": "«ArkLib».Data.Foo", "type": "internal"},
                      {"id": "ArkLib.Data.Foo", "type": "internal"}],
            "edges": [],
        })
        self.assertEqual(
            data["nodes"],
            [{"id": "ArkLib.Data.Foo", "type": "internal"}])


if __name__ == "__main__":
    unittest.main()
