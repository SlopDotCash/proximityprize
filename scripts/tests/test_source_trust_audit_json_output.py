"""The --json inventory must not overwrite a Lean source or traceback.

`--json ArkLib/Foo.lean` replaced the scanned source with the inventory
JSON and exited 0; a directory squatting on `--json` tracebacked after
the report had already printed.
"""
import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "source_trust_audit_json",
    Path(__file__).parents[1] / "source-trust-audit.py")
audit = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = audit
SPEC.loader.exec_module(audit)


class JsonOutputTests(unittest.TestCase):
    def run_main(self, out: Path) -> int:
        with patch.object(audit, "scan_tree", return_value=[]), \
                patch.object(sys, "argv", ["audit", "--json", str(out)]):
            return audit.main()

    def test_json_over_lean_source_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "A.lean"
            source.write_text("def Foo : Nat := 1\n", encoding="utf-8")
            self.assertNotEqual(self.run_main(source), 0)
            self.assertIn("def Foo", source.read_text(encoding="utf-8"))

    def test_linked_inventory_paths_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "A.lean"
            source.write_text("def x := 2", encoding="utf-8")
            link = Path(tmp) / "link.json"
            link.symlink_to(source)
            alias = Path(tmp) / "alias.json"
            alias.hardlink_to(source)
            for path in (link, alias):
                with self.subTest(path=path):
                    self.assertEqual(self.run_main(path), 2)
            self.assertEqual(source.read_text(encoding="utf-8"), "def x := 2")

    def test_json_squatted_by_directory_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "inventory"
            out.mkdir()
            self.assertNotEqual(self.run_main(out), 0)
            self.assertTrue(out.is_dir())


if __name__ == "__main__":
    unittest.main()
