"""A crafted diff path must not read Lean files outside the repository."""
import importlib.util
import os
import sys
import tempfile
import types
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
if "google.generativeai" not in sys.modules:
    _genai = types.ModuleType("google.generativeai")
    _genai.GenerativeModel = object
    _google = types.ModuleType("google")
    _google.generativeai = _genai
    sys.modules["google"] = _google
    sys.modules["google.generativeai"] = _genai

spec = importlib.util.spec_from_file_location("sorry_tracker", SCRIPTS / "sorry-tracker.py")
sorry_tracker = importlib.util.module_from_spec(spec)
sys.modules["sorry_tracker"] = sorry_tracker
spec.loader.exec_module(sorry_tracker)


class DiffPathEscapeTests(unittest.TestCase):
    def run_diff(self, base, diff_path_text):
        root = base / "repo"
        root.mkdir(exist_ok=True)
        diff_path = base / "change.diff"
        diff_path.write_text(
            f"diff --git a/x b/x\n--- a/x\n+++ b/{diff_path_text}\n"
            "@@ -0,0 +1,2 @@\n+theorem outside : True := by\n+  sorry\n",
            encoding="utf-8")
        return sorry_tracker.find_sorries_in_diff(str(diff_path), str(root), False)

    def test_parent_escape_is_skipped(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "Outside.lean").write_text(
                "theorem outside : True := by\n  sorry\n", encoding="utf-8")
            self.assertEqual(self.run_diff(base, "../Outside.lean"), [])

    def test_absolute_escape_is_skipped(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            outside = base / "Outside.lean"
            outside.write_text(
                "theorem outside : True := by\n  sorry\n", encoding="utf-8")
            self.assertEqual(self.run_diff(base, str(outside)), [])

    @unittest.skipUnless(os.name == "posix", "symlinks need POSIX")
    def test_symlink_escape_is_skipped(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            outside = base / "Outside.lean"
            outside.write_text(
                "theorem outside : True := by\n  sorry\n", encoding="utf-8")
            root = base / "repo"
            (root / "ArkLib").mkdir(parents=True)
            (root / "ArkLib" / "Linked.lean").symlink_to(outside)
            self.assertEqual(self.run_diff(base, "ArkLib/Linked.lean"), [])

    def test_inside_file_still_reported(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            root = base / "repo"
            (root / "ArkLib").mkdir(parents=True)
            (root / "ArkLib" / "Foo.lean").write_text(
                "theorem inside : True := by\n  sorry\n", encoding="utf-8")
            found = self.run_diff(base, "ArkLib/Foo.lean")
            self.assertEqual([item["decl_name"] for item in found], ["inside"])


if __name__ == "__main__":
    unittest.main()
