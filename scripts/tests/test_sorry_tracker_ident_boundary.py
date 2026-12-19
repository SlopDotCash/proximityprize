"""`sorry'` and `Foo.sorry` are names, not proof holes.

The tracker matched `\\bsorry\\b`, but `'` continues a Lean identifier and a
preceding `.` makes a qualified name, so a complete proof referencing a
declaration called `sorry'` or `Foo.sorry` got a bogus proof-obligation
issue. (scripts/sorry_census.py already bounds its token the same way.)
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


class IdentBoundary(unittest.TestCase):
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

    def test_primed_identifier_is_not_a_hole(self) -> None:
        self.assertEqual(
            self.run_diff("def sorry' : Nat := 1\ntheorem t : Nat := sorry'\n"), [])

    def test_qualified_name_is_not_a_hole(self) -> None:
        self.assertEqual(
            self.run_diff("def Foo.sorry : Nat := 1\ntheorem t : Nat := Foo.sorry\n"), [])

    def test_banged_and_questioned_identifiers_are_not_holes(self) -> None:
        self.assertEqual(
            self.run_diff("def sorry! : Nat := 1\ndef sorry? : Nat := 2\n"), [])

    def test_name_literal_is_not_a_hole(self) -> None:
        # `` `sorry `` is a name literal: it names a declaration, it does
        # not elaborate the `sorry` tactic (sorry_census.py excludes the
        # same spelling).
        self.assertEqual(
            self.run_diff("def t : Lean.Name := `sorry\n"), [])
        self.assertEqual(
            self.run_diff("def t : Lean.Name := ``sorry\n"), [])
        self.assertEqual(
            self.run_diff("def t : Lean.Name := `Foo.sorry\n"), [])

    def test_sorry_inside_syntax_quotation_still_reported(self) -> None:
        found = self.run_diff("macro \"x\" : tactic => `(by sorry)\n")
        self.assertEqual([f["line_num"] for f in found], [1])

    def test_real_sorry_still_reported(self) -> None:
        found = self.run_diff("theorem t : True := by\n  sorry\n")
        self.assertEqual([(f["line_num"], f["decl_name"]) for f in found], [(2, "t")])


if __name__ == "__main__":
    unittest.main()
