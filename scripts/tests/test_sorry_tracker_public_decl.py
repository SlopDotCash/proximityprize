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


class PublicDeclTest(unittest.TestCase):
    def test_two_public_theorems(self):
        text = "public theorem alpha : True := by sorry\npublic theorem beta : True := by sorry\n"
        self.assertEqual(run_diff(text), [(1, "alpha"), (2, "beta")])

    def test_plain_then_public(self):
        text = "theorem plain : True := by sorry\npublic theorem beta : True := by sorry\n"
        self.assertEqual(run_diff(text), [(1, "plain"), (2, "beta")])

    def test_multiline_public(self):
        text = "public\ntheorem multi : True := by sorry\n"
        self.assertEqual(run_diff(text), [(2, "multi")])

    def test_attributes_quoted_name_and_commented_decl(self):
        text = ("@[simp] public theorem A.«some name» : True := by\n"
                "/-\npublic theorem wrong : True := by sorry\n-/\n  sorry\n")
        self.assertEqual(run_diff(text), [(5, "A.«some name»")])

    def test_plain_regression(self):
        text = "theorem plain : True := by sorry\n"
        self.assertEqual(run_diff(text), [(1, "plain")])


if __name__ == "__main__":
    unittest.main()
