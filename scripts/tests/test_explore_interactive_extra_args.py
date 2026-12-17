"""Interactive explore commands must not silently drop extra tokens.

`info ArkLib.Foo ArkLib.Bar` reported only the first module, `top 5
extra` ignored the trailing token, and `quit now` quit the session --
each extra argument was dropped with no sign anything was wrong, the
interactive twin of the combined mode flags the CLI dispatch already
refuses. A command with the wrong number of tokens is now an invalid
command, and the session continues.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis/explore_dependencies.py")


class ExploreInteractiveExtraArgsTest(unittest.TestCase):
    def run_interactive(self, commands):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(json.dumps({
                "nodes": [{"id": "ArkLib.Foo", "type": "module"},
                          {"id": "ArkLib.Bar", "type": "module"}],
                "edges": [{"source": "ArkLib.Bar",
                           "target": "ArkLib.Foo"}],
            }), encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(graph), "--interactive"],
                input=commands, capture_output=True, text=True)

    def test_extra_tokens_are_invalid_not_dropped(self):
        result = self.run_interactive(
            "info ArkLib.Foo ArkLib.Bar\n"
            "top 1 extra\n"
            "path ArkLib.Foo ArkLib.Bar extra\n"
            "quit now\n"
            "quit\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.count("Invalid command"), 4,
                         result.stdout)
        self.assertNotIn("Module: ArkLib.Foo", result.stdout)
        self.assertNotIn("Top 1 modules", result.stdout)
        self.assertNotIn("Dependency path", result.stdout)

    def test_exact_commands_still_run(self):
        result = self.run_interactive(
            "info ArkLib.Foo\ntop 1\nquit\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Module: ArkLib.Foo", result.stdout)
        self.assertIn("Top 1 modules", result.stdout)
        self.assertNotIn("Invalid command", result.stdout)


if __name__ == "__main__":
    unittest.main()
