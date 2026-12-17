"""Combined explore_dependencies mode flags must not be silently dropped.

``main`` dispatched with an if/elif chain over ``--info``, ``--category``,
``--top``, ``--path`` and ``--interactive``, so passing two modes ran only
the first and exited 0 -- even when the dropped mode named a module or
category that does not exist and would have failed on its own. The modes
are mutually exclusive; argparse should refuse the combination.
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


class CombinedModeFlags(unittest.TestCase):
    def run_explorer(self, *args):
        with tempfile.NamedTemporaryFile(
                "w", suffix=".json", delete=False) as handle:
            json.dump(DATA, handle)
            path = handle.name
        self.addCleanup(Path(path).unlink, missing_ok=True)
        return subprocess.run(
            [sys.executable, str(SCRIPT), path, *args],
            capture_output=True, text=True, timeout=30)

    def test_combined_modes_are_refused(self):
        for args in (
                ("--info", "ArkLib", "--category", "Nope"),
                ("--category", "Data", "--top", "1"),
                ("--top", "1", "--path", "ArkLib", "Nope"),
                ("--info", "ArkLib", "--interactive"),
                ("--path", "ArkLib", "ArkLib", "--top", "1"),
        ):
            with self.subTest(args=args):
                result = self.run_explorer(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("not allowed with", result.stderr)

    def test_single_mode_still_runs(self):
        result = self.run_explorer("--info", "ArkLib")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Module: ArkLib", result.stdout)


if __name__ == "__main__":
    unittest.main()
