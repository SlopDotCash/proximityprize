"""A catalog with duplicate JSON keys is refused, not silently truncated."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1] / "kb"
          / "find_dedup_candidates.py")
VALID = '{"files": {}, "stats": {}}'


def run(catalog):
    with tempfile.TemporaryDirectory() as tmp:
        inp = Path(tmp) / "decls.json"
        out = Path(tmp) / "report.md"
        inp.write_text(catalog, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--in", str(inp),
             "--out", str(out)], capture_output=True, text=True)
        return result, out.exists()


class DuplicateJsonKeysTests(unittest.TestCase):
    def test_duplicate_top_level_key_is_refused(self):
        result, written = run(
            '{"files": {"a.lean": {"declarations": []}},'
            ' "files": {}, "stats": {}}')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate key", result.stdout + result.stderr)
        self.assertFalse(written)

    def test_duplicate_nested_key_is_refused(self):
        result, written = run(
            '{"files": {}, "stats": {"ArkLib": {"files": 1,'
            ' "files": 2, "declarations": 0}}}')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate key", result.stdout + result.stderr)
        self.assertFalse(written)

    def test_valid_catalog_still_writes(self):
        result, written = run(VALID)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(written)


if __name__ == "__main__":
    unittest.main()
