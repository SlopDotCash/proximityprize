"""The changed-module audit must stop an import list at every command head.

The continuation walk after an `import` line stops at a line starting with
a command keyword, but its keyword list was missing heads the dependency
graph's copy already has (`seal`, `unseal`, `declare_syntax_cat`,
`include`, `omit`, ...).  A file whose imports are followed by
`seal ArkLib.Foo` therefore recorded a bogus import of `ArkLib/Foo.lean`:
the audit then selected (or failed on a sourceless) module the file never
imports.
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


class NextCommandTest(unittest.TestCase):
    def test_import_list_stops_at_seal_and_friends(self):
        for command in (
            "seal ArkLib.Foo",
            "unseal ArkLib.Foo",
            "declare_syntax_cat ArkLib.Foo",
            "include ArkLib.Foo",
            "omit ArkLib.Foo",
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    audit.parse_imports(
                        "import ArkLib.A\n" + command + "\n"),
                    ["ArkLib/A.lean"])

    def test_real_continuation_still_kept(self):
        self.assertEqual(
            audit.parse_imports("import ArkLib.A\n  ArkLib.B\n"),
            ["ArkLib/A.lean", "ArkLib/B.lean"])


if __name__ == "__main__":
    unittest.main()
