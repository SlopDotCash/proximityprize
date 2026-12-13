#!/usr/bin/env python3
"""revert_nav: <div/> opens a div in HTML, so it nests inside the nav."""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("revert_nav", ROOT / "scripts/revert_nav.py")
REVERT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REVERT)


class RevertNavSelfClosingDivTests(unittest.TestCase):
    def test_self_closing_div_inside_nav_nests(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(
                'a<div id="arklib-global-nav"><div/>nav</div>tail</div>b',
                encoding="utf-8")
            REVERT.revert_nav(directory)
            self.assertEqual(page.read_text(encoding="utf-8"), "ab")

    def test_self_closing_nav_div_is_unclosed(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text('<div id="arklib-global-nav"/>nav', encoding="utf-8")
            with self.assertRaises(RuntimeError):
                REVERT.revert_nav(directory)


if __name__ == "__main__":
    unittest.main()
