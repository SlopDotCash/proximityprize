#!/usr/bin/env python3
"""revert_nav must remove only the injected global_nav.css link.

Matching the href by suffix also removed a page's own stylesheet whose
name merely ends with the injected name (``foo-global_nav.css``), deleting
markup the injection never added.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("revert_nav", ROOT / "scripts/revert_nav.py")
REVERT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REVERT)


class RevertNavCssBasenameTests(unittest.TestCase):
    def test_lookalike_stylesheet_is_kept_and_injected_link_removed(self):
        own = '<link rel="stylesheet" href="../foo-global_nav.css">'
        injected = '<link rel="stylesheet" href="../global_nav.css">'
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(own + injected + "<p>keep</p>", encoding="utf-8")
            REVERT.revert_nav(directory)
            self.assertEqual(page.read_text(encoding="utf-8"), own + "<p>keep</p>")


if __name__ == "__main__":
    unittest.main()
