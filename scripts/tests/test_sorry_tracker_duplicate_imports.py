#!/usr/bin/env python3
"""A module imported twice is read into the issue context once.

`import ArkLib.Data.Lib` plus `public import ArkLib.Data.Lib` (or a
repeated import line) made find_and_read_imports append the file's
whole content once per mention, duplicating it in the proof-wanted
issue context.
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


class DuplicateImportTests(unittest.TestCase):
    def test_twice_imported_module_is_read_once(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lib = root / "ArkLib" / "Data"
            lib.mkdir(parents=True)
            (lib / "Lib.lean").write_text("-- Lib content\n", encoding="utf-8")
            (lib / "Nat.lean").write_text("-- Nat content\n", encoding="utf-8")
            found = tracker.find_and_read_imports(
                "import ArkLib.Data.Lib\n"
                "public import ArkLib.Data.Lib\n"
                "import ArkLib.Data.Nat ArkLib.Data.Lib\n",
                str(root), False)
            self.assertEqual(found.count("-- Lib content"), 1)
            self.assertEqual(found.count("-- Nat content"), 1)
            self.assertLess(found.index("-- Lib content"),
                            found.index("-- Nat content"))


if __name__ == "__main__":
    unittest.main()
