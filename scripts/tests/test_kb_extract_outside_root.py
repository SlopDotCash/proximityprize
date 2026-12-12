"""Tests for declaration extraction roots outside the repository."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as ed


class OutsideRootTests(unittest.TestCase):
    def test_single_lean_file_outside_repo_is_catalogued(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "Foo.lean"
            lean.write_text("def foo := 1\n", encoding="utf-8")
            self.assertEqual(ed.lean_files_under(lean), [lean.resolve()])
            payload = ed.extract_declarations([lean])
            self.assertEqual(
                list(payload["files"].values())[0]["declarations"][0]["name"],
                "foo",
            )

    def test_dotdot_root_spelling_does_not_crash(self):
        # A root spelled through `..` segments (as `--root ../<repo>/...`
        # produces) still names the same in-repo directory.
        direct = ed.REPO_ROOT / "ArkLib" / "Data" / "CodingTheory"
        spelled = ed.REPO_ROOT / ".." / ed.REPO_ROOT.name / "ArkLib" / "Data" / "CodingTheory"
        self.assertEqual(ed.lean_files_under(spelled), ed.lean_files_under(direct))
        self.assertTrue(ed.lean_files_under(direct))


if __name__ == "__main__":
    unittest.main()
