"""A sorry in a non-ASCII-named file must still be tracked.

Git C-quotes such paths in diff headers
(`diff --git "a/ArkLib/Caf\\303\\251.lean" "b/ArkLib/Caf\\303\\251.lean"`).
Splitting that line on ` b/` left a trailing quote on the name, so it no
longer ended in `.lean` and every added sorry in the file was skipped.
The post-image path comes from the `+++` header, unquoted.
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

spec = importlib.util.spec_from_file_location(
    "sorry_tracker_quoted", SCRIPTS / "sorry-tracker.py")
sorry_tracker = importlib.util.module_from_spec(spec)
sys.modules["sorry_tracker_quoted"] = sorry_tracker
spec.loader.exec_module(sorry_tracker)


class QuotedDiffPathTests(unittest.TestCase):
    def test_sorry_in_quoted_path_is_found(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Café.lean").write_text(
                "theorem x : True := by\n  sorry\n", encoding="utf-8")
            diff_path = root / "change.diff"
            diff_path.write_text(
                'diff --git "a/ArkLib/Caf\\303\\251.lean" '
                '"b/ArkLib/Caf\\303\\251.lean"\n'
                '--- "a/ArkLib/Caf\\303\\251.lean"\n'
                '+++ "b/ArkLib/Caf\\303\\251.lean"\n'
                "@@ -1,2 +1,2 @@\n"
                " theorem x : True := by\n"
                "-  trivial\n"
                "+  sorry\n",
                encoding="utf-8")
            sorries = sorry_tracker.find_sorries_in_diff(
                str(diff_path), str(root), False)
            self.assertEqual(len(sorries), 1)
            self.assertEqual(sorries[0]["file_path"], "ArkLib/Café.lean")
            self.assertEqual(sorries[0]["line_num"], 2)


if __name__ == "__main__":
    unittest.main()
