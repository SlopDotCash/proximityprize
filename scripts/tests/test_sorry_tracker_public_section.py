"""A public section's bare `end` must not pop the enclosing namespace.

Canonical module files open `@[expose] public section`, but the
tracker's scope walk recognised only a bare `section` line. A public
section pushed no frame, so its bare `end` popped the namespace and
every later sorry in that namespace lost its qualified prefix: the
stable id read `foo@file` instead of `A.foo@file`, colliding with a
top-level `foo` and skipping its issue as a duplicate.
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


class PublicSectionTest(unittest.TestCase):
    def test_public_section_bare_end_keeps_namespace(self):
        text = ("namespace A\n"
                "public section\n"
                "theorem inside : True := trivial\n"
                "end\n"
                "theorem foo : True := by sorry\n"
                "end A\n")
        self.assertEqual(run_diff(text), ["A.foo@ArkLib/Foo.lean"])

    def test_exposed_public_section_bare_end_keeps_namespace(self):
        text = ("namespace A\n"
                "@[expose] public section\n"
                "theorem inside : True := trivial\n"
                "end\n"
                "theorem foo : True := by sorry\n"
                "end A\n")
        self.assertEqual(run_diff(text), ["A.foo@ArkLib/Foo.lean"])

    def test_named_public_section_keeps_namespace(self):
        text = ("namespace A\n"
                "public section S\n"
                "theorem inside : True := trivial\n"
                "end S\n"
                "theorem foo : True := by sorry\n"
                "end A\n")
        self.assertEqual(run_diff(text), ["A.foo@ArkLib/Foo.lean"])

    def test_plain_section_unchanged(self):
        text = ("namespace A\n"
                "section\n"
                "theorem inside : True := trivial\n"
                "end\n"
                "theorem foo : True := by sorry\n"
                "end A\n")
        self.assertEqual(run_diff(text), ["A.foo@ArkLib/Foo.lean"])

    def test_closed_namespace_still_unqualifies(self):
        text = ("namespace A\n"
                "theorem inside : True := trivial\n"
                "end A\n"
                "theorem foo : True := by sorry\n")
        self.assertEqual(run_diff(text), ["foo@ArkLib/Foo.lean"])


if __name__ == "__main__":
    unittest.main()
