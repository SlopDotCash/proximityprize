"""The sorry-tracker import walk must stop at the next command head.

`find_and_read_imports` collects module names on the lines after an
`import` line until a line starting with a command keyword. Its
`NEXT_COMMAND` list was shorter than the one in
`scripts/check-research-boundary.py`: it lacked `attribute`, `export`
and the other heads whose arguments may name a local module, so

    import ArkLib.Data.Lib
    attribute [simp] ArkLib.Data.Nat

read `ArkLib.Data.Nat` (and the bare word `attribute`) as further
imports and pulled that file into the `proof wanted` prompt context,
even though nothing imports it.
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


class SorryTrackerNextCommandTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        ark = self.root / "ArkLib" / "Data"
        ark.mkdir(parents=True, exist_ok=True)
        (ark / "Lib.lean").write_text("-- ArkLib.Data.Lib\n", encoding="utf-8")
        (ark / "Nat.lean").write_text("-- ArkLib.Data.Nat\n", encoding="utf-8")

    def tearDown(self):
        self._tmp.cleanup()

    def read(self, content):
        return tracker.find_and_read_imports(content, str(self.root), False)

    def test_attribute_line_is_not_an_import(self):
        found = self.read(
            "import ArkLib.Data.Lib\n"
            "attribute [simp] ArkLib.Data.Nat\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertNotIn("Content from: ArkLib.Data.Nat", found)
        self.assertNotIn("Content from: attribute", found)

    def test_export_line_is_not_an_import(self):
        found = self.read(
            "import ArkLib.Data.Lib\n"
            "export ArkLib.Data.Nat (foo)\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertNotIn("Content from: ArkLib.Data.Nat", found)

    def test_attribute_prefix_line_is_not_an_import(self):
        found = self.read(
            "import ArkLib.Data.Lib\n"
            "@[simp] ArkLib.Data.Nat\n"
            "theorem t : True := trivial\n")
        self.assertNotIn("Content from: ArkLib.Data.Nat", found)

    def test_continuation_modules_still_resolve(self):
        found = self.read(
            "import\n"
            "  ArkLib.Data.Lib\n"
            "  ArkLib.Data.Nat\n"
            "attribute [simp] ArkLib.Data.Lib\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertIn("Content from: ArkLib.Data.Nat", found)


if __name__ == "__main__":
    unittest.main()
