"""The dedup report must reject a catalog with duplicate JSON keys.

Plain ``json.loads`` keeps the last duplicate, so a declarations
catalog carrying two ``files`` objects rendered the report from the
last copy only, silently dropping the first copy's declarations.
The sibling kb loaders already reject duplicate keys.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


class DedupDuplicateKeysTests(unittest.TestCase):
    def run_cli(self, catalog_text):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        catalog = root / "decls.json"
        catalog.write_text(catalog_text, encoding="utf-8")
        out = root / "dedup.md"
        argv = ["find_dedup_candidates.py", "--in", str(catalog),
                "--out", str(out)]
        with mock.patch.object(sys, "argv", argv):
            return dedup.main(), out

    def test_duplicate_files_key_is_refused(self):
        text = ('{"files": {"a.lean": {"declarations": []}}, '
                '"files": {}, "stats": {}}')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            catalog = root / "decls.json"
            catalog.write_text(text, encoding="utf-8")
            out = root / "dedup.md"
            argv = ["find_dedup_candidates.py", "--in", str(catalog),
                    "--out", str(out)]
            with mock.patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit) as ctx:
                    dedup.main()
            self.assertIn("duplicate key", str(ctx.exception))
            self.assertFalse(out.exists())

    def test_well_formed_catalog_still_renders(self):
        code, out = self.run_cli('{"files": {}, "stats": {}}')
        self.assertEqual(code, 0)
        self.assertIn("dedup-candidate report", out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
