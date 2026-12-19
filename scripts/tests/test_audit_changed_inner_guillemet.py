"""An inner guillemet in a quoted module component is part of the name.

`ArkLib.«Foo«Bar»` is the module in `ArkLib/Foo«Bar.lean`: only the
outer pair of guillemets delimits the component, and a `«` inside the
quotes is name text (a `»` would close the component).  `module_path`
dropped every `«`/`»` character, so that import was mapped onto the
distinct `ArkLib/FooBar.lean` -- the audit then treated the real source
as sourceless (or, when both files exist, audited the wrong module's
imports).  `module_times.source_path` keeps the inner `«`.
"""

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "audit", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class InnerGuillemetTest(unittest.TestCase):
    def test_inner_guillemet_stays_in_the_component(self):
        self.assertEqual(
            audit.module_path("ArkLib.«Foo«Bar»"), "ArkLib/Foo«Bar.lean")

    def test_import_of_inner_guillemet_module(self):
        self.assertEqual(
            audit.parse_imports("import ArkLib.«Foo«Bar»\n"),
            ["ArkLib/Foo«Bar.lean"])

    def test_outer_pair_and_dotted_component_unchanged(self):
        self.assertEqual(
            audit.module_path("«ArkLib».Foo"), "ArkLib/Foo.lean")
        self.assertEqual(
            audit.module_path("ArkLib.«Foo.Bar»"), "ArkLib/Foo.Bar.lean")
        self.assertEqual(audit.module_path("ArkLib.Foo"), "ArkLib/Foo.lean")


if __name__ == "__main__":
    unittest.main()
