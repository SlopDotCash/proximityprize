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


class SorryTrackerLiveImportTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        for name in ("Foo", "Bar"):
            path = self.root / "ArkLib" / f"{name}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"-- content of {name}\n", encoding="utf-8")

    def tearDown(self):
        self._tmp.cleanup()

    def read(self, content):
        return tracker.find_and_read_imports(content, str(self.root), False)

    def test_import_in_block_comment_is_not_read(self):
        found = self.read("/-\nimport ArkLib.Foo\n-/\nimport ArkLib.Bar\n")
        self.assertNotIn("content of Foo", found)
        self.assertIn("content of Bar", found)

    def test_import_in_string_is_not_read(self):
        found = self.read('def s := "\nimport ArkLib.Foo\n"\nimport ArkLib.Bar\n')
        self.assertNotIn("content of Foo", found)
        self.assertIn("content of Bar", found)

    def test_module_and_prelude_import_headers_are_read(self):
        self.assertIn("content of Foo", self.read("module import ArkLib.Foo\n"))
        self.assertIn("content of Bar", self.read("prelude import ArkLib.Bar\n"))


if __name__ == "__main__":
    unittest.main()
