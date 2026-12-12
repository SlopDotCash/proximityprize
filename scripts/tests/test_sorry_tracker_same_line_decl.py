"""A one-line declaration's `sorry` belongs to that declaration.

The backward header search started on the line *before* the sorry, so
`theorem b : True := by sorry` following `theorem a ... := by sorry` was
attributed to `a` (and a lone one-liner to no declaration at all): the
created issue named the wrong theorem and its stable ID collided with the
previous declaration's.
"""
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


class SameLineDecl(unittest.TestCase):
    def run_diff(self, file_text: str) -> list[dict]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(file_text, encoding="utf-8")
            lines = file_text.splitlines()
            diff = (
                "diff --git a/ArkLib/Foo.lean b/ArkLib/Foo.lean\n"
                "--- a/ArkLib/Foo.lean\n"
                "+++ b/ArkLib/Foo.lean\n"
                f"@@ -0,0 +1,{len(lines)} @@\n"
                + "".join("+" + line + "\n" for line in lines)
            )
            diff_path = root / "change.diff"
            diff_path.write_text(diff, encoding="utf-8")
            return sorry_tracker.find_sorries_in_diff(str(diff_path), str(root), False)

    def test_lone_one_line_theorem_is_named(self) -> None:
        found = self.run_diff("theorem oneLine : True := by sorry\n")
        self.assertEqual([(f["line_num"], f["decl_name"]) for f in found],
                         [(1, "oneLine")])
        self.assertIn("theorem oneLine", found[0]["snippet"])

    def test_second_one_liner_is_not_attributed_to_the_first(self) -> None:
        found = self.run_diff(
            "theorem a : True := by sorry\n"
            "theorem b : True := by sorry\n")
        self.assertEqual([(f["line_num"], f["decl_name"]) for f in found],
                         [(1, "a"), (2, "b")])

    def test_multiline_declaration_still_attributed(self) -> None:
        found = self.run_diff("theorem multi : True := by\n  sorry\n")
        self.assertEqual([(f["line_num"], f["decl_name"]) for f in found],
                         [(2, "multi")])


if __name__ == "__main__":
    unittest.main()
