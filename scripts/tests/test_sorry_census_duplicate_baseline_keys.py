"""A sorry baseline with duplicate JSON keys must be refused.

Plain ``json.loads`` is last-wins, so
``{"holes": [...], "holes": []}`` silently dropped the reviewed
baseline holes and the reverse spelling silently invented them.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "sorry_census.py"


class DuplicateBaselineKeyTests(unittest.TestCase):
    def run_census(self, baseline_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            baseline = root / "baseline.json"
            baseline.write_text(baseline_text, encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), "--root", str(root),
                 "--baseline", str(baseline), "--fail-on-holes"],
                capture_output=True, text=True)

    def test_duplicate_holes_key_fails_cleanly(self):
        for text in (
            '{"holes": [{"file": "ArkLib/Foo.lean", "decl": "x"}],'
            ' "holes": []}',
            '{"holes": [],'
            ' "holes": [{"file": "ArkLib/Foo.lean", "decl": "x"}]}',
            '{"holes": [{"file": "ArkLib/Foo.lean",'
            ' "file": "ArkLib/Bar.lean", "decl": "x"}]}',
        ):
            with self.subTest(text=text):
                result = self.run_census(text)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("duplicate key", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
