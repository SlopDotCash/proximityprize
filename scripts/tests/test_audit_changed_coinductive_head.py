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


class CoinductiveHeadTest(unittest.TestCase):
    def test_import_list_stops_at_coinductive_and_add_decl_doc(self):
        for command in (
            "coinductive ArkLib.Foo.Bar where",
            'add_decl_doc ArkLib.Foo.Bar "docs"',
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
