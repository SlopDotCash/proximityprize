"""Stable IDs must distinguish same-named and anonymous declarations.

The issue duplicate check keyed only on the short declaration name, so
`A.foo` and `B.foo` in one file shared the ID `foo@file`, and every
anonymous `example` shared `@file`: the second sorry was silently
skipped as a duplicate of the first and never got an issue.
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


class StableId(unittest.TestCase):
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

    def test_same_short_name_in_different_namespaces(self) -> None:
        found = self.run_diff(
            "namespace A\n"
            "theorem foo : True := by sorry\n"
            "end A\n"
            "namespace B\n"
            "theorem foo : True := by sorry\n"
            "end B\n")
        self.assertEqual(
            [f["stable_id"] for f in found],
            ["A.foo@ArkLib/Foo.lean", "B.foo@ArkLib/Foo.lean"])

    def test_quoted_namespace_component(self) -> None:
        found = self.run_diff(
            "namespace «Foo Bar»\n"
            "theorem foo : True := by sorry\n"
            "end «Foo Bar»\n")
        self.assertEqual([f["stable_id"] for f in found],
                         ["«Foo Bar».foo@ArkLib/Foo.lean"])

    def test_anonymous_examples_do_not_collide(self) -> None:
        found = self.run_diff(
            "example : True := by sorry\n"
            "example : True := by sorry\n")
        self.assertEqual(
            [f["stable_id"] for f in found],
            ["@ArkLib/Foo.lean:1", "@ArkLib/Foo.lean:2"])

    def test_section_end_does_not_pop_namespace(self) -> None:
        found = self.run_diff(
            "namespace A\n"
            "section S\n"
            "end S\n"
            "theorem foo : True := by sorry\n"
            "end A\n")
        self.assertEqual([f["stable_id"] for f in found],
                         ["A.foo@ArkLib/Foo.lean"])


if __name__ == "__main__":
    unittest.main()
