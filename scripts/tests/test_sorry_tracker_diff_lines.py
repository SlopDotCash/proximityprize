"""find_sorries_in_diff must take the added line's number from the hunk header.

The old code ignored the `@@` hunk headers and re-found each added `sorry`
line by its text in the full file, taking the first identical line. When a
file already contained the same line (two `sorry`s with identical text, the
usual shape), the tracker reported the first one's line, declaration and
snippet, so the GitHub issue it created pointed at the wrong theorem and the
wrong `#L` anchor. The hunk header is the only source that says which
occurrence was added.
"""
import importlib.util
import sys
import tempfile
import types
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]

# google.generativeai is only used when sorry-tracker calls the Gemini API;
# stub it so the module imports without the package installed.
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


class FindSorriesInDiffLineNumbers(unittest.TestCase):
    def run_diff(self, file_text: str, diff_text: str) -> list[dict]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(file_text, encoding="utf-8")
            diff_path = root / "change.diff"
            diff_path.write_text(diff_text, encoding="utf-8")
            return sorry_tracker.find_sorries_in_diff(
                str(diff_path), str(root), False)

    @staticmethod
    def header(path: str = "ArkLib/Foo.lean") -> str:
        return (f"diff --git a/{path} b/{path}\n"
                f"--- a/{path}\n"
                f"+++ b/{path}\n")

    def test_duplicate_sorry_line_reports_the_added_one(self) -> None:
        file_text = (
            "theorem first (n : Nat) : n = n := by\n"
            "  sorry\n"
            "\n"
            "theorem second (n : Nat) : n = n := by\n"
            "  sorry\n"
        )
        diff = self.header() + (
            "@@ -2,4 +2,5 @@\n"
            "   sorry\n"
            " \n"
            " theorem second (n : Nat) : n = n := by\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 5)
        self.assertEqual(found[0]["decl_name"], "second")
        self.assertIn("theorem second", found[0]["snippet"])

    def test_first_sorry_is_still_reported(self) -> None:
        file_text = (
            "theorem first (n : Nat) : n = n := by\n"
            "  sorry\n"
        )
        diff = self.header() + (
            "@@ -1,1 +1,2 @@\n"
            " theorem first (n : Nat) : n = n := by\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 2)
        self.assertEqual(found[0]["decl_name"], "first")

    def test_removed_lines_do_not_advance_the_new_file_number(self) -> None:
        # Post-change file: the `exact rfl` line is gone, so the added sorry
        # sits at line 4 even though the hunk started at line 1.
        file_text = (
            "theorem first (n : Nat) : n = n := by\n"
            "\n"
            "theorem second (n : Nat) : n = n := by\n"
            "  sorry\n"
        )
        # The hunk removes the `exact rfl` line and adds the sorry below it.
        diff = self.header() + (
            "@@ -1,4 +1,4 @@\n"
            " theorem first (n : Nat) : n = n := by\n"
            "-  exact rfl\n"
            " \n"
            " theorem second (n : Nat) : n = n := by\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 4)
        self.assertEqual(found[0]["decl_name"], "second")

    def test_sorry_in_a_second_hunk_uses_that_hunks_numbers(self) -> None:
        file_text = (
            "theorem first (n : Nat) : n = n := by\n"
            "  sorry\n"
            "\n"
            "theorem second (n : Nat) : n = n := by\n"
            "  sorry\n"
        )
        diff = self.header() + (
            "@@ -1,1 +1,2 @@\n"
            " theorem first (n : Nat) : n = n := by\n"
            "+  sorry\n"
            "@@ -2,2 +3,3 @@\n"
            " \n"
            " theorem second (n : Nat) : n = n := by\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual([item["line_num"] for item in found], [2, 5])
        self.assertEqual([item["decl_name"] for item in found],
                         ["first", "second"])

    def test_added_line_past_the_end_of_file_is_skipped(self) -> None:
        file_text = "theorem first (n : Nat) : n = n := by\n  sorry\n"
        diff = self.header() + (
            "@@ -1,1 +1,2 @@\n"
            " theorem first (n : Nat) : n = n := by\n"
            "+  sorry\n"
            "@@ -99,0 +99,1 @@\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 2)


if __name__ == "__main__":
    unittest.main()
