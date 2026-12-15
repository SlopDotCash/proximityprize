"""The module-times table is JSON; a non-JSON table path is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "module_times.py"


class ModuleTimesNonJsonTableTests(unittest.TestCase):
    def run_update(self, root, table):
        (root / "ArkLib").mkdir(exist_ok=True)
        (root / "ArkLib" / "Foo.lean").write_text(
            "theorem foo : True := trivial\n", encoding="utf-8")
        log = root / "build.log"
        log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPT), "update", str(table), str(log),
             "--root", str(root)], capture_output=True, text=True)

    def test_non_json_table_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "table", "table.json.gz",
                         "Foo.lean"):
                table = root / name
                table.write_text("keep me\n", encoding="utf-8")
                result = self.run_update(root, table)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(table.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_table_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("arklib-module-times.json",
                         "arklib-module-times.JSON"):
                table = root / name
                result = self.run_update(root, table)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("ArkLib.Foo", table.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
