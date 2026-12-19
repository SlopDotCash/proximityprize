"""A non-regular dedup catalog is refused instead of blocking.

``--in`` was read with ``read_text`` unchecked, so a FIFO at the
catalog path blocked the report forever waiting for a writer. The
sibling kb loaders refuse a non-regular generated file by name.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "find_dedup_candidates.py"


class DedupNonRegularCatalogTest(unittest.TestCase):
    @unittest.skipUnless(hasattr(os, "mkfifo"), "needs mkfifo")
    def test_fifo_catalog_is_refused_by_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "declarations.json"
            os.mkfifo(catalog)
            result = subprocess.run(
                [sys.executable, str(SCRIPT),
                 "--in", str(catalog), "--out", str(Path(tmp) / "dedup.md")],
                capture_output=True, text=True, timeout=30,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("not a regular file", result.stderr)


if __name__ == "__main__":
    unittest.main()
