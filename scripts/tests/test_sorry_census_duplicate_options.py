"""Refuse duplicate scalar arguments to sorry_census.py.

Plain argparse ``store`` is last-wins, so ``--out a.json --out b.json``
silently wrote the census to ``b.json`` and dropped ``a.json``, and a
repeated ``--root``/``--baseline`` likewise re-aimed the census or its
gate baseline instead of refusing the ambiguous command line.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/sorry_census.py"


class SorryCensusDuplicateOptions(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_duplicate_scalar_options_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            report = root / "report.json"
            cases = [
                ["--root", str(root), "--root", str(root)],
                ["--root", str(root), "--out", str(report),
                 "--out=" + str(root / "other.json")],
                ["--root", str(root),
                 "--baseline", str(root / "a.json"),
                 "--baseline", str(root / "b.json")],
            ]
            for args in cases:
                with self.subTest(args=args):
                    result = self.run_script(*args)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertIn("may only be given once", result.stderr)
                    self.assertFalse(report.exists())

    def test_single_spellings_still_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            report = root / "report.json"
            result = self.run_script(
                "--root", str(root),
                "--baseline", str(root / "missing.json"),
                "--out", str(report),
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(report.is_file())


if __name__ == "__main__":
    unittest.main()
