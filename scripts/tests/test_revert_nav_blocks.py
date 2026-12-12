#!/usr/bin/env python3
"""revert_nav must remove every injected nav block, and fail on an unclosed one.

It removed only the first `arklib-global-nav` block per page and silently
left an unclosed block in place, exiting 0 either way -- so a page could
keep its nav while the revert reported success.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("revert_nav", ROOT / "scripts/revert_nav.py")
REVERT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REVERT)

NAV = '<div id="arklib-global-nav"><div class="container">nav</div></div>'


class RevertNavBlocksTests(unittest.TestCase):
    def test_every_nav_block_is_removed(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(f"{NAV}mid{NAV}end", encoding="utf-8")
            REVERT.revert_nav(directory)
            self.assertEqual(page.read_text(encoding="utf-8"), "midend")

    def test_unclosed_nav_block_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(
                '<div id="arklib-global-nav"><div>nav</div>end', encoding="utf-8")
            with self.assertRaises(RuntimeError):
                REVERT.revert_nav(directory)


if __name__ == "__main__":
    unittest.main()
