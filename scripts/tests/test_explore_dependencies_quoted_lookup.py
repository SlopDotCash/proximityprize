"""Quoted module spellings must find the canonical graph node.

The generator canonicalises `«ArkLib».Foo` and `ArkLib.«Foo»` to the
`ArkLib.Foo` node (keeping `ArkLib.«Foo.Bar»` quoted, a different module),
but the explorer prefixed the raw spelling with `ArkLib.` and reported
the module not found.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "explore_dependencies.py")


class QuotedLookupTests(unittest.TestCase):
    def run_explore(self, *args, commands=None):
        graph = {"nodes": [{"id": "ArkLib.Foo", "type": "internal"},
                           {"id": "ArkLib.«Foo Bar»", "type": "internal"},
                           {"id": "ArkLib.all", "type": "internal"},
                           {"id": "ArkLib.«Foo.Bar»", "type": "internal"}],
                 "edges": []}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "graph.json"
            path.write_text(json.dumps(graph), encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(path), *args],
                capture_output=True, text=True, input=commands, timeout=30)

    def test_quoted_spellings_find_canonical_node(self):
        for spelling in ("«ArkLib».Foo", "ArkLib.«Foo»", "«Foo»"):
            with self.subTest(spelling=spelling):
                result = self.run_explore("--info", spelling)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("Module: ArkLib.Foo", result.stdout)

    def test_interactive_lookup_preserves_spaces_and_literal_all(self):
        result = self.run_explore(
            "--interactive",
            commands="info «Foo Bar»\ncategory «ArkLib».«Foo Bar»\ninfo all\nquit\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Module: ArkLib.«Foo Bar»", result.stdout)
        self.assertIn("Category: ArkLib.«Foo Bar»", result.stdout)
        self.assertIn("Module: ArkLib.all", result.stdout)

    def test_dotted_quoted_component_stays_quoted(self):
        result = self.run_explore("--info", "ArkLib.«Foo.Bar»")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Module: ArkLib.«Foo.Bar»", result.stdout)


if __name__ == "__main__":
    unittest.main()
