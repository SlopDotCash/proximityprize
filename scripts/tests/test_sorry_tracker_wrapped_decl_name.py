"""A declaration name that wraps, follows a comment, or follows an
instance priority still names its sorry.

The tracker read the declaration name only on the header line, so
`theorem\\n  after : True := sorry`, `theorem -- note\\n  after ...`,
and `instance (priority := low) foo ...` all filed their proof
obligation with no declaration name: the issue title fell back to
"near line N" and the stable id to the line-based form instead of the
qualified name, unlike the census, which attributes wrapped names.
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
    return [(item["line_num"], item["decl_name"], item["stable_id"]) for item in result]


class WrappedDeclNameTest(unittest.TestCase):
    def test_wrapped_name(self):
        text = "theorem\n  after : True := sorry\n"
        self.assertEqual(run_diff(text), [(2, "after", "after@ArkLib/Foo.lean")])

    def test_comment_then_wrapped_name(self):
        text = "theorem -- the main result\n  after : True := sorry\n"
        self.assertEqual(run_diff(text), [(2, "after", "after@ArkLib/Foo.lean")])

    def test_comment_line_then_wrapped_name(self):
        text = "theorem\n  -- a note\n  after : True := sorry\n"
        self.assertEqual(run_diff(text), [(3, "after", "after@ArkLib/Foo.lean")])

    def test_blank_line_then_wrapped_name(self):
        text = "theorem\n\n  after : True := sorry\n"
        self.assertEqual(run_diff(text), [(3, "after", "after@ArkLib/Foo.lean")])

    def test_instance_priority_same_line(self):
        text = "instance (priority := low) foo : Inhabited Nat := ⟨sorry⟩\n"
        self.assertEqual(run_diff(text), [(1, "foo", "foo@ArkLib/Foo.lean")])

    def test_instance_priority_wrapped(self):
        text = "instance\n  (priority := low) foo : Inhabited Nat := ⟨sorry⟩\n"
        self.assertEqual(run_diff(text), [(2, "foo", "foo@ArkLib/Foo.lean")])

    def test_wrapped_name_in_namespace_qualifies(self):
        text = "namespace A\ntheorem\n  foo : True := sorry\nend A\n"
        self.assertEqual(run_diff(text), [(3, "foo", "A.foo@ArkLib/Foo.lean")])

    def test_anonymous_example_stays_anonymous(self):
        text = "example\n  : True := sorry\n"
        self.assertEqual(run_diff(text), [(2, "", "@ArkLib/Foo.lean:2")])

    def test_anonymous_instance_stays_anonymous(self):
        text = "instance\n  : Inhabited Nat := ⟨sorry⟩\n"
        self.assertEqual(run_diff(text), [(2, "", "@ArkLib/Foo.lean:2")])

    def test_plain_and_quoted_unchanged(self):
        text = ("theorem plain : True := by sorry\n"
                "theorem A.«some name» : True := by sorry\n")
        self.assertEqual(
            run_diff(text),
            [(1, "plain", "plain@ArkLib/Foo.lean"),
             (2, "A.«some name»", "A.«some name»@ArkLib/Foo.lean")])


if __name__ == "__main__":
    unittest.main()
