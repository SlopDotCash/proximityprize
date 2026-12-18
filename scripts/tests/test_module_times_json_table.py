"""The module-times table is written only to a .json path.

``update <table> <logs...>`` refused a symlinked or hard-linked table, a
table aliasing an input log, and a .lean table -- but any other plain
source or config file (lakefile.toml, a scripts/*.py) passed every check
and the final ``write_text`` overwrote it with the JSON timing table.
The table is JSON and CI writes arklib-module-times.json, so only a
.json table is accepted.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import module_times


class JsonTableTest(unittest.TestCase):
    def run_update(self, table, log, root):
        with patch.object(sys, "argv", [
                "module_times.py", "update", str(table), str(log),
                "--root", str(root)]):
            module_times.main()

    def test_existing_source_files_are_refused_and_intact(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            for name in ("lakefile.toml", "writer.py", "notes.md"):
                with self.subTest(name=name):
                    source = root / name
                    text = "keep me\n"
                    source.write_text(text, encoding="utf-8")
                    with self.assertRaises(SystemExit) as caught:
                        self.run_update(source, log, root)
                    self.assertEqual(caught.exception.code, 2)
                    self.assertEqual(source.read_text(), text)

    def test_new_non_json_table_is_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            for name in ("table.txt", "table"):
                with self.subTest(name=name):
                    table = root / name
                    with self.assertRaises(SystemExit) as caught:
                        self.run_update(table, log, root)
                    self.assertEqual(caught.exception.code, 2)
                    self.assertFalse(table.exists())

    def test_json_table_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(
                "theorem foo : True := trivial\n", encoding="utf-8")
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            table = root / "arklib-module-times.JSON"
            self.run_update(table, log, root)
            self.assertIn("ArkLib.Foo", table.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
