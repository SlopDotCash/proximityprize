"""explore_dependencies must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so a repeated ``--info`` (or
``--category``/``--top``/``--path``) silently dropped the first value,
a repeated ``-i`` was accepted, and ``--inf`` abbreviated ``--info``.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "explore_dependencies.py")
DATA = {"nodes": [{"id": "ArkLib", "type": "module"},
                  {"id": "ArkLib.Data", "type": "module"}], "edges": []}


class DuplicateOptionsTests(unittest.TestCase):
    def run_explorer(self, *args):
        with tempfile.NamedTemporaryFile(
                "w", suffix=".json", delete=False) as handle:
            json.dump(DATA, handle)
            path = handle.name
        self.addCleanup(Path(path).unlink, missing_ok=True)
        return subprocess.run(
            [sys.executable, str(SCRIPT), path, *args],
            capture_output=True, text=True, timeout=30)

    def test_duplicate_options_are_refused(self):
        for args in (
                ("--info", "ArkLib", "--info", "ArkLib.Data"),
                ("--category", "Data", "--category", "Other"),
                ("--top", "1", "--top", "2"),
                ("--path", "ArkLib", "ArkLib.Data",
                 "--path", "ArkLib.Data", "ArkLib"),
                ("-i", "--interactive"),
        ):
            with self.subTest(args=args):
                result = self.run_explorer(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)

    def test_abbreviated_option_is_refused(self):
        result = self.run_explorer("--inf", "ArkLib")
        self.assertEqual(result.returncode, 2)
        self.assertIn("unrecognized arguments", result.stderr)

    def test_single_mode_still_runs(self):
        result = self.run_explorer("--info", "ArkLib")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Module: ArkLib", result.stdout)


if __name__ == "__main__":
    unittest.main()
