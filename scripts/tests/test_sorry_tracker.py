"""Added sorries must be attributed by diff position, not by text search.

A bare ``sorry`` line usually repeats in a file. Searching the post-image
for the first identical line attributes a newly added sorry to the earliest
declaration, so its issue gets the wrong line, declaration and stable ID
(and is then skipped as a duplicate of the earlier one).
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import types
import unittest


try:
    import google.generativeai  # noqa: F401
except ImportError:
    # find_sorries_in_diff does not use the Gemini client; stub it so the
    # module imports with the standard library only.
    google = types.ModuleType("google")
    google.generativeai = types.ModuleType("google.generativeai")
    sys.modules.setdefault("google", google)
    sys.modules["google.generativeai"] = google.generativeai

SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker", Path(__file__).resolve().parents[1] / "sorry-tracker.py")
tracker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tracker)

SOURCE = ("theorem first : True := by\n"
          "  sorry\n"
          "theorem second : True := by\n"
          "  sorry\n")


class SorryTrackerTests(unittest.TestCase):
    def find(self, diff_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Test.lean").write_text(SOURCE, encoding="utf-8")
            diff = root / "change.diff"
            diff.write_text(diff_text, encoding="utf-8")
            return tracker.find_sorries_in_diff(str(diff), str(root), False)

    def test_repeated_sorry_line_is_attributed_to_the_added_declaration(self):
        found = self.find(
            "diff --git a/Test.lean b/Test.lean\n"
            "--- a/Test.lean\n"
            "+++ b/Test.lean\n"
            "@@ -1,2 +1,4 @@\n"
            " theorem first : True := by\n"
            "   sorry\n"
            "+theorem second : True := by\n"
            "+  sorry\n")
        self.assertEqual(
            [(s["file_path"], s["line_num"], s["decl_name"]) for s in found],
            [("Test.lean", 4, "second")])

    def test_removed_lines_do_not_shift_the_post_image_line_number(self):
        found = self.find(
            "diff --git a/Test.lean b/Test.lean\n"
            "--- a/Test.lean\n"
            "+++ b/Test.lean\n"
            "@@ -1,3 +1,4 @@\n"
            " theorem first : True := by\n"
            "-  trivial\n"
            "   sorry\n"
            "+theorem second : True := by\n"
            "+  sorry\n")
        self.assertEqual(
            [(s["line_num"], s["decl_name"]) for s in found],
            [(4, "second")])


if __name__ == "__main__":
    unittest.main()
