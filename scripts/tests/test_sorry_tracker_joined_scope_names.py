"""A guillemet-quoted scope name joined to its keyword still opens/closes the scope.

Lean accepts `namespace«A»`, `section«S»` and `end«S»`: « is a token
boundary, the same spelling `lean_lexer._IMPORT_LINE` allows after
`import` (`import«Foo»`). The tracker's scope walk required whitespace
after `namespace`/`section`/`end`, so a joined namespace never
qualified its sorries (stable id `foo@file` instead of `«A».foo@file`,
colliding with a top-level `foo`), a joined section pushed no frame
(so its bare `end` popped the namespace), and a joined `end«S»`
popped nothing.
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
    return [item["stable_id"] for item in result]


class JoinedScopeNamesTest(unittest.TestCase):
    def test_joined_namespace_qualifies(self):
        ids = run_diff("namespace«A»\ntheorem foo : True := sorry\n")
        self.assertEqual(ids, ["«A».foo@ArkLib/Foo.lean"])

    def test_joined_dotted_namespace_qualifies(self):
        ids = run_diff("namespace«A».B\ntheorem foo : True := sorry\n")
        self.assertEqual(ids, ["«A».B.foo@ArkLib/Foo.lean"])

    def test_joined_section_and_end_keep_namespace(self):
        ids = run_diff(
            "namespace A\nsection«S»\nend«S»\ntheorem bar : True := sorry\n")
        self.assertEqual(ids, ["A.bar@ArkLib/Foo.lean"])

    def test_joined_section_bare_end_keeps_namespace(self):
        ids = run_diff(
            "namespace A\nsection«S»\nend\ntheorem bar : True := sorry\n")
        self.assertEqual(ids, ["A.bar@ArkLib/Foo.lean"])

    def test_spaced_controls_unchanged(self):
        self.assertEqual(
            run_diff("namespace A\ntheorem foo : True := sorry\n"),
            ["A.foo@ArkLib/Foo.lean"])
        self.assertEqual(
            run_diff("namespace «A»\ntheorem foo : True := sorry\n"),
            ["«A».foo@ArkLib/Foo.lean"])
        self.assertEqual(
            run_diff("namespace A\nend A\ntheorem foo : True := sorry\n"),
            ["foo@ArkLib/Foo.lean"])

    def test_keyword_prefix_identifier_is_not_a_scope(self):
        self.assertEqual(
            run_diff("namespaceFoo\ntheorem foo : True := sorry\n"),
            ["foo@ArkLib/Foo.lean"])


if __name__ == "__main__":
    unittest.main()
