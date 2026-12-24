"""A research alias nested behind a symlinked directory must be reported.

research_aliases enumerated directory links with ``rglob('*')``, which
does not descend into a symlinked directory. With ``ArkLib/Foo`` linked
to ``../Shared`` and ``Shared/Bar`` linked into
``ArkLib/Research/Empty``, the alias ``ArkLib/Foo/Bar`` was never seen;
the target is empty, so no production source or shared inode gave it
away either, and the boundary check passed.
"""
import importlib.util
import sys
from pathlib import Path
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "check_research_boundary", SCRIPTS / "check-research-boundary.py")
BOUNDARY = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BOUNDARY)


class NestedSymlinkAliasTests(unittest.TestCase):
    def test_alias_behind_symlinked_directory_is_reported(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Shared").mkdir()
            (root / "ArkLib" / "Research" / "Empty").mkdir(parents=True)
            (root / "ArkLib" / "Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "Foo").symlink_to(
                root / "Shared", target_is_directory=True)
            (root / "Shared" / "Bar").symlink_to(
                root / "ArkLib" / "Research" / "Empty",
                target_is_directory=True)
            aliases = BOUNDARY.research_aliases(root)
            self.assertEqual(
                aliases,
                ["ArkLib/Foo/Bar: production path aliases research "
                 "source ArkLib/Research/Empty"])

    def test_symlink_cycle_still_terminates_without_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib" / "Research").mkdir(parents=True)
            (root / "ArkLib" / "Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "Loop").symlink_to(
                root / "ArkLib", target_is_directory=True)
            self.assertEqual(BOUNDARY.research_aliases(root), [])


if __name__ == "__main__":
    unittest.main()
