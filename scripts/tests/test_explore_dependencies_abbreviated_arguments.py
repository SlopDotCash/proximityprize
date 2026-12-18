"""Abbreviated long options must not be accepted as spelled modes.

argparse accepts unambiguous prefixes by default, so ``--t 5`` ran the
--top mode and ``--inf ArkLib.Foo`` ran --info even though the caller
never spelled either flag; a truncated flag in a scripted invocation
silently selected a mode instead of failing as a usage error.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis/explore_dependencies.py")


class ExploreAbbreviatedArgumentsTest(unittest.TestCase):
    def run_script(self, graph, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(graph), *args],
            capture_output=True, text=True)

    def test_abbreviated_modes_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(json.dumps({"nodes": [], "edges": []}),
                             encoding="utf-8")
            for args in (("--t", "5"), ("--inf", "ArkLib.Foo"),
                         ("--cat", "ArkLib"), ("--inter",)):
                with self.subTest(args=args):
                    result = self.run_script(graph, *args)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertIn("unrecognized arguments", result.stderr)

    def test_spelled_mode_still_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(json.dumps({"nodes": [], "edges": []}),
                             encoding="utf-8")
            result = self.run_script(graph, "--top", "5")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("Top 5 modules", result.stdout)


if __name__ == "__main__":
    unittest.main()
