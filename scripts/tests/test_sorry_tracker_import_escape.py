#!/usr/bin/env python3
"""Quoted import components must not read files outside the checkout.

`find_and_read_imports` unquotes `«…»` components and joins them into a
path unchecked, so `import «..».«..».secret` (or a component containing
`/` or an absolute path) resolved outside the repo and its content was
concatenated into the Gemini prompt / issue context.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import types
import unittest

try:
    import google.generativeai  # noqa: F401
except ImportError:
    google = types.ModuleType("google")
    google.generativeai = types.ModuleType("google.generativeai")
    sys.modules.setdefault("google", google)
    sys.modules["google.generativeai"] = google.generativeai

SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker", Path(__file__).resolve().parents[1] / "sorry-tracker.py")
tracker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tracker)


class SorryTrackerImportEscapeTests(unittest.TestCase):
    def test_dotdot_and_slash_components_do_not_escape(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            root = base / "repo"
            root.mkdir()
            (base / "secret.lean").write_text("SECRET\n", encoding="utf-8")
            (root / "Local.lean").write_text("-- local\n", encoding="utf-8")
            content = tracker.find_and_read_imports(
                "import «..».secret\n"
                "import «../secret»\n"
                "import Local\n",
                str(root), web_search=False)
            self.assertNotIn("SECRET", content)
            self.assertIn("-- local", content)


if __name__ == "__main__":
    unittest.main()
