"""Production modules behind a symlinked directory must be scanned.

production_sources used rglob, which does not descend into symlinked
directories, and research_aliases only flags links resolving into
ArkLib/Research. ArkLib/Foo -> ../Shared therefore hid
Shared/Bar.lean -- a production module ArkLib.Foo.Bar importing
ArkLib.Research -- from the boundary check entirely.
"""
import importlib.util
import sys
from pathlib import Path
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SCRIPT = SCRIPTS / "check-research-boundary.py"
spec = importlib.util.spec_from_file_location("check_research_boundary",
                                              SCRIPT)
BOUNDARY = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BOUNDARY)


class ResearchBoundarySymlinkedDirTests(unittest.TestCase):
    def test_symlinked_directory_sources_are_scanned(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            shared = root / "Shared"
            shared.mkdir()
            (shared / "Bar.lean").write_text(
                "import ArkLib.Research.Secret\n", encoding="utf-8")
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            (root / "ArkLib/Foo").symlink_to(shared, target_is_directory=True)
            sources = BOUNDARY.production_sources(root)
            relative = [path.relative_to(root).as_posix() for path in sources]
            self.assertIn("ArkLib/Foo/Bar.lean", relative)
            bar = root / "ArkLib/Foo/Bar.lean"
            self.assertEqual(
                BOUNDARY.research_imports(bar.read_text(encoding="utf-8")),
                [(1, "ArkLib.Research.Secret")])

    def test_symlink_cycle_terminates_without_duplicates(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            (root / "ArkLib/Loop").symlink_to(
                root / "ArkLib", target_is_directory=True)
            sources = BOUNDARY.production_sources(root)
            relative = [path.relative_to(root).as_posix() for path in sources]
            self.assertEqual(relative, ["ArkLib/Fine.lean"])


if __name__ == "__main__":
    unittest.main()
