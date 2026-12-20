import importlib.util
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


def run_diff(text):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        target = root / "ArkLib" / "Foo.lean"
        target.parent.mkdir(parents=True)
        target.write_text(text, encoding="utf-8")
        lines = text.splitlines()
        diff_path = root / "change.diff"
        diff_path.write_text(
            "diff --git a/ArkLib/Foo.lean b/ArkLib/Foo.lean\n"
            "--- a/ArkLib/Foo.lean\n"
            "+++ b/ArkLib/Foo.lean\n"
            f"@@ -0,0 +1,{len(lines)} @@\n"
            + "".join("+" + line + "\n" for line in lines),
            encoding="utf-8")
        return sorry_tracker.find_sorries_in_diff(str(diff_path), str(root), False)


class SequentialCommandTests(unittest.TestCase):
    def decl_of(self, text):
        rows = run_diff(text)
        self.assertEqual(len(rows), 1, text)
        return rows[0]["decl_name"]

    def test_second_same_line_declaration_owns_its_sorry(self):
        self.assertEqual(
            self.decl_of("theorem a : True := trivial theorem b : True := by sorry\n"), "b")
        self.assertEqual(
            self.decl_of("theorem a : True := trivial private theorem b : True := by sorry\n"), "b")
        self.assertEqual(
            self.decl_of("theorem a : True := trivial @[simp] theorem b : True := by sorry\n"), "b")

    def test_header_after_a_same_line_scope_command_is_found(self):
        self.assertEqual(
            self.decl_of("namespace Foo theorem b : True := by sorry\n"), "b")
        self.assertEqual(
            self.decl_of("variable (x : Nat) theorem b : True := by sorry\n"), "b")

    def test_header_after_the_sorry_does_not_steal_it(self):
        self.assertEqual(
            self.decl_of("theorem a : True := by sorry theorem b : True := trivial\n"), "a")

    def test_ordinary_attribution_unchanged(self):
        self.assertEqual(self.decl_of("theorem a : True := by\n  sorry\n"), "a")
        self.assertEqual(
            self.decl_of("theorem a : True := trivial\ntheorem b : True := by sorry\n"), "b")


if __name__ == "__main__":
    unittest.main()
