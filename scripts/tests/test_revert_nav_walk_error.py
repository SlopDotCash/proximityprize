"""revert_nav must not report success when a directory cannot be walked.

os.walk ignores scandir errors by default, so an unreadable
subdirectory was silently skipped: every page under it kept the
injected nav while the run reported success. The symlinked-directory
and symlinked-page cases already refuse for exactly that reason.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "revert_nav.py"
SPEC = importlib.util.spec_from_file_location("revert_nav", SCRIPT)
assert SPEC and SPEC.loader
REVERT = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = REVERT
SPEC.loader.exec_module(REVERT)

NAV = '<div id="arklib-global-nav"><div>nav</div></div>'


class RevertNavWalkErrorTest(unittest.TestCase):
    def test_unreadable_subdirectory_is_refused(self):
        def fake_walk(directory, onerror=None):
            if onerror is not None:
                onerror(PermissionError(13, "Permission denied", "locked"))
            return iter([])

        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(REVERT.os, "walk", fake_walk):
                with self.assertRaises(RuntimeError) as caught:
                    REVERT.revert_nav(directory)
            self.assertIn("locked", str(caught.exception))

    def test_readable_tree_still_reverts(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(NAV + "body", encoding="utf-8")
            REVERT.revert_nav(directory)
            self.assertEqual(page.read_text(encoding="utf-8"), "body")


if __name__ == "__main__":
    unittest.main()
