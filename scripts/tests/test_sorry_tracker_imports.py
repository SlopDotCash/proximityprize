"""`find_and_read_imports` must resolve every form of a Lean import command.

Two defects, both silent (the imported file's content just never reached the
`proof wanted` issue's context):

* the package map keyed directories by `str.capitalize()`, which lowercases
  the tail, so imports from `CompPoly`, `VCVio`, `PolyFun` or `ProofWidgets`
  never resolved even though those packages are real dependencies;
* the import regex only understood a plain single-module `import X`, so it
  dropped `public import` (the form canonical ArkLib files use), read `all`
  as the module of `import all X`, read only the first module of
  `import A B`, and ignored module names on the lines after a bare `import`;
* a guillemet-quoted component was never unquoted before the path lookup, so
  `import «my-module».Foo` looked for `«my-module»/Foo.lean` instead of
  `my-module/Foo.lean` (nalaa-tralalaa's review on #909).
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


class SorryTrackerImportTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        packages = self.root / ".lake" / "packages"
        # Directory names exactly as Lake creates them from the require names.
        for package, module in [
            ("CompPoly", "CompPoly/Univariate/Basic.lean"),
            ("VCVio", "VCVio/Foo.lean"),
            ("PolyFun", "PolyFun/X.lean"),
            ("mathlib", "Mathlib/Data/Nat/Basic.lean"),
            ("batteries", "Batteries/Data/List.lean"),
            ("proofwidgets", "ProofWidgets/Component.lean"),
            ("LeanSearchClient", "LeanSearchClient/Api.lean"),
        ]:
            path = packages / package / module
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"-- content of {module}\n", encoding="utf-8")
        ark = self.root / "ArkLib" / "Data"
        ark.mkdir(parents=True, exist_ok=True)
        (ark / "Lib.lean").write_text("-- ArkLib.Data.Lib\n", encoding="utf-8")
        (ark / "Nat.lean").write_text("-- ArkLib.Data.Nat\n", encoding="utf-8")
        # Quoted components: a hyphenated package root and a component that
        # itself holds a dot (one component, not two path segments).
        dashed = self.root / "my-module"
        dashed.mkdir(parents=True, exist_ok=True)
        (dashed / "Foo.lean").write_text("-- my-module Foo\n", encoding="utf-8")
        dotted = self.root / "a.b"
        dotted.mkdir(parents=True, exist_ok=True)
        (dotted / "Foo.lean").write_text("-- a.b Foo\n", encoding="utf-8")

    def tearDown(self):
        self._tmp.cleanup()

    def read(self, content):
        return tracker.find_and_read_imports(content, str(self.root), False)

    def test_camel_case_package_directories_resolve(self):
        found = self.read(
            "import CompPoly.Univariate.Basic\n"
            "import VCVio.Foo\n"
            "import PolyFun.X\n"
            "import ProofWidgets.Component\n"
            "import LeanSearchClient.Api\n")
        for module in ["CompPoly.Univariate.Basic", "VCVio.Foo", "PolyFun.X",
                       "ProofWidgets.Component", "LeanSearchClient.Api"]:
            self.assertIn(f"Content from: {module}", found)

    def test_lowercase_package_directories_still_resolve(self):
        found = self.read(
            "import Mathlib.Data.Nat.Basic\n"
            "import Batteries.Data.List\n")
        self.assertIn("Content from: Mathlib.Data.Nat.Basic", found)
        self.assertIn("Content from: Batteries.Data.List", found)

    def test_public_import_resolves(self):
        found = self.read(
            "public import ArkLib.Data.Lib\ntheorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)

    def test_import_all_reads_the_module_not_all(self):
        found = self.read(
            "import all CompPoly.Univariate.Basic\ntheorem t : True := trivial\n")
        self.assertIn("Content from: CompPoly.Univariate.Basic", found)
        self.assertNotIn("Content from: all", found)

    def test_multi_module_import_line_reads_every_module(self):
        found = self.read(
            "import ArkLib.Data.Lib VCVio.Foo\ntheorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertIn("Content from: VCVio.Foo", found)

    def test_bare_import_continuation_lines_resolve(self):
        found = self.read(
            "import\n"
            "  ArkLib.Data.Lib\n"
            "  ArkLib.Data.Nat\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertIn("Content from: ArkLib.Data.Nat", found)

    def test_continuation_stops_at_the_next_command(self):
        # An `open` line is the next command, not another module name.
        found = self.read(
            "import ArkLib.Data.Lib\n"
            "open ArkLib.Data.Nat\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertNotIn("Content from: ArkLib.Data.Nat", found)

    def test_trailing_comment_is_not_a_module(self):
        found = self.read(
            "import ArkLib.Data.Lib -- trailing comment\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: ArkLib.Data.Lib", found)
        self.assertNotIn("Content from: trailing", found)
        self.assertNotIn("Content from: comment", found)

    def test_quoted_component_is_unquoted_before_lookup(self):
        found = self.read(
            "import «my-module».Foo ArkLib.«Data».Lib\n"
            "theorem t : True := trivial\n")
        self.assertIn("Content from: «my-module».Foo", found)
        self.assertIn("Content from: ArkLib.«Data».Lib", found)

    def test_quoted_component_holding_a_dot_is_one_component(self):
        found = self.read(
            "import «a.b».Foo\ntheorem t : True := trivial\n")
        self.assertIn("Content from: «a.b».Foo", found)


if __name__ == "__main__":
    unittest.main()
