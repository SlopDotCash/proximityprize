"""Abbreviated explore_dependencies mode flags must not run a mode.

argparse accepts any unambiguous long-option prefix by default, so
``--inf ArkLib`` ran the info mode and ``--inter`` dropped into
interactive mode: a truncated flag silently did the work of the full
spelling instead of refusing the mistyped command line.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "explore_dependencies.py")
DATA = {
    "nodes": [
        {"id": "ArkLib", "type": "module"},
        {"id": "ArkLib.Data", "type": "module"},
    ],
    "edges": [],
}


class AbbreviatedModeFlags(unittest.TestCase):
    def run_explorer(self, *args):
        with tempfile.NamedTemporaryFile(
                "w", suffix=".json", delete=False) as handle:
            json.dump(DATA, handle)
            path = handle.name
        self.addCleanup(Path(path).unlink, missing_ok=True)
        return subprocess.run(
            [sys.executable, str(SCRIPT), path, *args],
            capture_output=True, text=True, timeout=30, input="")

    def test_abbreviated_modes_are_refused(self):
        for args in (
                ("--inf", "ArkLib"),
                ("--cat", "Data"),
                ("--to", "1"),
                ("--pa", "ArkLib", "ArkLib"),
                ("--inter",),
        ):
            with self.subTest(args=args):
                result = self.run_explorer(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_exact_mode_still_runs(self):
        result = self.run_explorer("--info", "ArkLib")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Module: ArkLib", result.stdout)


if __name__ == "__main__":
    unittest.main()
