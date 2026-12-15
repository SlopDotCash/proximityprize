#!/usr/bin/env python3
"""remap_downstream_imports must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so ``--che`` silently
ran the read-only check exactly as ``--check`` would, instead of refusing
the truncated command line. The exact ``--help`` spelling still works.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/remap_downstream_imports.py"


class RemapDownstreamAbbrevArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        for abbreviated in (["--che"], ["--c"], ["--h"]):
            with self.subTest(abbreviated=abbreviated):
                result = self.run_script(*abbreviated)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_exact_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("--check", result.stdout)


if __name__ == "__main__":
    unittest.main()
