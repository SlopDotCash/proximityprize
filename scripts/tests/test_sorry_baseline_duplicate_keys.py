"""A sorry baseline with duplicate keys is malformed, not last-wins."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "sorry_census.py"


class SorryBaselineDuplicateKeysTests(unittest.TestCase):
    def run_census(self, root, baseline_text):
        (root / "ArkLib").mkdir(exist_ok=True)
        baseline = root / "sorry_baseline.json"
        baseline.write_text(baseline_text, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--baseline", str(baseline)], capture_output=True, text=True)

    def test_duplicate_keys_are_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for text in (
                    '{"holes": [], "holes": [{"file": "ArkLib/Foo.lean",'
                    ' "decl": "foo"}]}',
                    '{"holes": [{"file": "ArkLib/Foo.lean",'
                    ' "file": "ArkLib/Bar.lean", "decl": "foo"}]}'):
                result = self.run_census(root, text)
                self.assertNotEqual(result.returncode, 0, text)
                self.assertIn("duplicate", result.stdout + result.stderr)

    def test_valid_baseline_still_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = self.run_census(Path(tmp), '{"holes": []}')
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
