"""Sorry-tracker issue links must name the default branch, not master.

The issue body hardcoded ``blob/master``, but this repository's
default branch is ``main``, so the "Link to the sorry on GitHub" in
every filed issue 404'd. A file path holding a space or ``#`` also
broke the URL at that character.
"""
import importlib.util
import sys
import types
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]

# google.generativeai is only used when sorry-tracker calls the Gemini
# API; stub it so the module imports without the package installed.
if "google.generativeai" not in sys.modules:
    _genai = types.ModuleType("google.generativeai")
    _genai.GenerativeModel = object
    _google = types.ModuleType("google")
    _google.generativeai = _genai
    sys.modules["google"] = _google
    sys.modules["google.generativeai"] = _genai

spec = importlib.util.spec_from_file_location(
    "sorry_tracker", SCRIPTS / "sorry-tracker.py")
sorry_tracker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sorry_tracker)


class SorryLinkTests(unittest.TestCase):
    def test_issue_body_links_to_default_branch_with_quoted_path(self):
        bodies = []
        sorry = {
            "file_path": "ArkLib/Foo Bar#1.lean",
            "line_num": 7,
            "decl_name": "foo",
            "stable_id": "foo@ArkLib/Foo Bar#1.lean",
            "snippet": "theorem foo : True := by sorry\n",
            "full_content": "theorem foo : True := by sorry\n",
            "imports_context": "",
        }
        args = SimpleNamespace(model="test-model", label="proof wanted")
        with mock.patch.object(sorry_tracker, "generate_ai_analysis",
                               return_value=""), \
                mock.patch.object(
                    sorry_tracker, "create_github_issue",
                    side_effect=lambda title, body, *rest: bodies.append(body)):
            sorry_tracker.process_sorries(
                [sorry], "SlopDotCash/proximityprize", "", args,
                default_branch="main")
        self.assertEqual(len(bodies), 1)
        self.assertIn(
            "https://github.com/SlopDotCash/proximityprize/blob/main/"
            "ArkLib/Foo%20Bar%231.lean#L7", bodies[0])
        self.assertNotIn("/blob/master/", bodies[0])


if __name__ == "__main__":
    unittest.main()
