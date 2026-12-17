"""An ordinary-identifier command after an import is not an import.

`find_and_read_imports` collected continuation lines until a line
starting with a NEXT_COMMAND keyword, keeping every module-shaped token
on the lines it swallowed. A command whose head is an ordinary
identifier -- `register_option foo : ArkLib.Data.Nat := true` or
`proof_wanted theorem t : ArkLib.Data.Nat := by sorry` -- starts with no
such keyword, so the walk swallowed it whole and read the module it
names as a further import, pulling that file into the `proof wanted`
issue context. The sibling import walks (check-research-boundary.py,
check_consolidation.py) already guard this: only a line whose every
token is a module name can continue an import list.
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
    # find_and_read_imports does not use the Gemini client; stub it so the
    # module imports with the standard library only.
    google = types.ModuleType("google")
    google.generativeai = types.ModuleType("google.generativeai")
    sys.modules.setdefault("google", google)
    sys.modules["google.generativeai"] = google.generativeai

SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker", Path(__file__).resolve().parents[1] / "sorry-tracker.py")
tracker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tracker)


class ImportContinuationGuardTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        ark = self.root / "ArkLib" / "Data"
        ark.mkdir(parents=True)
        (ark / "Lib.lean").write_text("-- ArkLib.Data.Lib\n", encoding="utf-8")
        (ark / "Nat.lean").write_text("-- ArkLib.Data.Nat\n", encoding="utf-8")

    def tearDown(self):
        self._tmp.cleanup()

    def read(self, content):
        return tracker.find_and_read_imports(content, str(self.root), False)

    def test_register_option_line_is_not_an_import(self):
        found = self.read(
            "import ArkLib.Data.Lib\n"
            "register_option foo : ArkLib.Data.Nat := true\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertNotIn("Content from: ArkLib.Data.Nat", found)

    def test_proof_wanted_line_is_not_an_import(self):
        found = self.read(
            "import ArkLib.Data.Lib\n"
            "proof_wanted theorem t : ArkLib.Data.Nat := by sorry\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertNotIn("Content from: ArkLib.Data.Nat", found)

    def test_genuine_continuation_still_resolves(self):
        found = self.read(
            "import\n"
            "ArkLib.Data.Lib\n"
            "ArkLib.Data.Nat -- note\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertIn("Content from: ArkLib.Data.Nat", found)

    def test_block_comment_continuation_still_resolves(self):
        found = self.read(
            "import\n"
            "ArkLib.Data.Lib /- note -/ ArkLib.Data.Nat\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertIn("Content from: ArkLib.Data.Nat", found)

    def test_quoted_space_component_does_not_end_the_list(self):
        found = self.read(
            "import\n"
            "«a b».Foo\n"
            "ArkLib.Data.Lib\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)


if __name__ == "__main__":
    unittest.main()
