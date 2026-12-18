"""An unreadable production subdirectory must not pass unaudited.

production_sources walked ArkLib with plain os.walk, which ignores
scandir errors by default. An unreadable subdirectory was therefore
skipped silently: production modules under it -- research imports
included -- were never checked, while the boundary check reported
that production does not import ArkLib.Research.
"""
import importlib.util
import sys
from pathlib import Path
import tempfile
import unittest
from unittest import mock


SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SCRIPT = SCRIPTS / "check-research-boundary.py"
spec = importlib.util.spec_from_file_location("check_research_boundary",
                                              SCRIPT)
BOUNDARY = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BOUNDARY)


class ResearchBoundaryWalkErrorTests(unittest.TestCase):
    def test_unreadable_subdirectory_is_refused(self):
        def fake_walk(directory, onerror=None, followlinks=False):
            if onerror is not None:
                onerror(PermissionError(
                    13, "Permission denied", "ArkLib/Locked"))
            yield (str(directory), [], ["Fine.lean"])

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            with mock.patch.object(BOUNDARY.os, "walk", fake_walk):
                with self.assertRaises(OSError) as caught:
                    BOUNDARY.production_sources(root)
            self.assertIn("ArkLib/Locked", str(caught.exception))

    def test_readable_tree_still_lists_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            sources = BOUNDARY.production_sources(root)
            relative = [path.relative_to(root).as_posix()
                        for path in sources]
            self.assertEqual(relative, ["ArkLib/Fine.lean"])


if __name__ == "__main__":
    unittest.main()
