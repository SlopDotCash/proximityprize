import contextlib
import importlib.util
import io
import os
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

sys.modules.setdefault("google", types.ModuleType("google"))
sys.modules.setdefault("google.generativeai", types.ModuleType("google.generativeai"))

SCRIPT = Path(__file__).resolve().parents[1] / "sorry-tracker.py"
spec = importlib.util.spec_from_file_location("sorry_tracker", SCRIPT)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def run_diff(text):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        target = root / "ArkLib" / "Foo.lean"
        target.parent.mkdir(parents=True)
        target.write_text(text, encoding="utf-8")
        payload = {
            "files": [
                {
                    "filename": "ArkLib/Foo.lean",
                    "patch": "@@ -0,0 +1 @@\n+" + "\n+".join(text.splitlines()) + "\n",
                }
            ]
        }
        old = os.getcwd()
        try:
            os.chdir(root)
            with patch.object(module, "get_pr_files", return_value=payload):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    result = module.track_pr(1)
        finally:
            os.chdir(old)
    return sorted((item["line"], item["decl"]) for item in result)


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

    def test_plain_regression(self):
        text = "theorem plain : True := by sorry\n"
        self.assertEqual(run_diff(text), [(1, "plain")])


if __name__ == "__main__":
    unittest.main()
