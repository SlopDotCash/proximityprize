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
            "--- a/ArkLib/Foo.lean\n+++ b/ArkLib/Foo.lean\n"
            f"@@ -0,0 +1,{len(lines)} @@\n"
            + "".join("+" + line + "\n" for line in lines),
            encoding="utf-8")
        result = sorry_tracker.find_sorries_in_diff(str(diff_path), str(root), False)
    return [(item["line_num"], item["decl_name"]) for item in result]


class DeclHeadsTest(unittest.TestCase):
    # The tracker's decl_regex must recognise the same declaration heads as
    # sorry_census.py's DECL_RE; otherwise a sorry in one of these
    # declarations is attributed to the previous declaration (or none).
    def test_nonrec_def(self):
        text = "nonrec def foo : Nat := sorry\n"
        self.assertEqual(run_diff(text), [(1, "foo")])

    def test_class_default_field(self):
        text = "class Foo where\n  x : Nat := sorry\n"
        self.assertEqual(run_diff(text), [(2, "Foo")])

    def test_coinductive(self):
        text = "coinductive Foo where\n  mk : Foo := sorry\n"
        self.assertEqual(run_diff(text), [(2, "Foo")])

    def test_class_inductive(self):
        text = "class inductive Foo where\n  | mk : Foo := sorry\n"
        self.assertEqual(run_diff(text), [(2, "Foo")])

    def test_nested_bracket_attribute(self):
        text = "@[simp [foo]] theorem bar : True := by sorry\n"
        self.assertEqual(run_diff(text), [(1, "bar")])

    def test_not_attributed_to_previous_decl(self):
        text = ("theorem first : True := by sorry\n"
                "nonrec def second : Nat := sorry\n")
        self.assertEqual(run_diff(text), [(1, "first"), (2, "second")])

    def test_plain_heads_unchanged(self):
        text = ("theorem plain : True := by sorry\n"
                "def foo : Nat := sorry\n"
                "inductive Bar where\n  | mk : Bar := sorry\n")
        self.assertEqual(run_diff(text), [(1, "plain"), (2, "foo"), (4, "Bar")])


if __name__ == "__main__":
    unittest.main()
