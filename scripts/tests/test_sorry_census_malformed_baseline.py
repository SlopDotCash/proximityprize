"""A malformed sorry baseline must be a clean census error.

The baseline JSON was indexed directly: a syntax error, a top-level
list, a missing ``holes`` key, or an entry without ``file``/``decl``
crashed the gate with a bare traceback instead of naming the baseline
as the problem.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "sorry_census.py"


class MalformedBaselineTests(unittest.TestCase):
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

    def test_malformed_baselines_fail_cleanly(self):
        for text in ("not json", "[]", "{}", '{"holes": {}}',
                     '{"holes": [{"file": "ArkLib/Foo.lean"}]}',
                     '{"holes": [{"file": 7, "decl": "foo"}]}'):
            with self.subTest(text=text):
                result = self.run_census(text)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("baseline", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
