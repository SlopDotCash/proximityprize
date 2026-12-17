import os
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "forbidden_tokens.py"
sys.path.insert(0, str(SCRIPT.parent))
import forbidden_tokens


def link(target: Path, at: Path, test: unittest.TestCase) -> None:
    try:
        os.symlink(target, at, target_is_directory=True)
    except (OSError, NotImplementedError):
        test.skipTest("symlinks unavailable")


class SymlinkedDirTest(unittest.TestCase):
    def test_default_scan_follows_a_symlinked_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text(
                "theorem a : True := trivial\n", encoding="utf-8")
            (root / "Shared").mkdir()
            (root / "Shared" / "Bad.lean").write_text(
                "theorem b : True := by native_decide\n", encoding="utf-8")
            link(root / "Shared", root / "ArkLib" / "Link", self)
            files, full, errors = forbidden_tokens.scan_plan([], root)
            self.assertEqual(errors, [])
            self.assertTrue(full)
            self.assertEqual(
                sorted(f.relative_to(root).as_posix() for f in files),
                ["ArkLib/A.lean", "ArkLib/Link/Bad.lean"])

    def test_link_into_tests_stays_excluded(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib" / "Tests").mkdir(parents=True)
            (root / "ArkLib" / "Tests" / "T.lean").write_text(
                "theorem t : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "A.lean").write_text(
                "theorem a : True := trivial\n", encoding="utf-8")
            link(root / "ArkLib" / "Tests", root / "ArkLib" / "Clients", self)
            files, _full, errors = forbidden_tokens.scan_plan([], root)
            self.assertEqual(errors, [])
            self.assertEqual([f.name for f in files], ["A.lean"])

    def test_link_cycle_terminates(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib" / "Sub").mkdir(parents=True)
            (root / "ArkLib" / "Sub" / "A.lean").write_text(
                "theorem a : True := trivial\n", encoding="utf-8")
            link(root / "ArkLib", root / "ArkLib" / "Sub" / "Loop", self)
            files, _full, errors = forbidden_tokens.scan_plan([], root)
            self.assertEqual(errors, [])
            self.assertEqual([f.name for f in files], ["A.lean"])

    def test_explicit_directory_argument_follows_links(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Shared").mkdir()
            (root / "Shared" / "Bad.lean").write_text(
                "theorem b : True := by native_decide\n", encoding="utf-8")
            (root / "Elsewhere").mkdir()
            link(root / "Shared", root / "Elsewhere" / "Link", self)
            files, _full, errors = forbidden_tokens.scan_plan(
                [str(root / "Elsewhere")], root)
            self.assertEqual(errors, [])
            self.assertEqual([f.name for f in files], ["Bad.lean"])


if __name__ == "__main__":
    unittest.main()
