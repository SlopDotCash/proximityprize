"""A squatted module-times table path must be a clean parser error.

With the table path left as a directory (or its parent as a regular
file), ``update`` read the logs and then crashed with an
IsADirectoryError/NotADirectoryError traceback from the write instead
of the parser error a missing log gets.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import module_times


class SquattedTableTest(unittest.TestCase):
    def run_update(self, table, log):
        with patch.object(sys, "argv", [
                "module_times.py", "update", str(table), str(log)]):
            with self.assertRaises(SystemExit) as caught:
                module_times.main()
        self.assertEqual(caught.exception.code, 2)

    def test_table_cannot_overwrite_input_log(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            text = "Built ArkLib.Foo (1.0s)\n"
            log.write_text(text, encoding="utf-8")
            self.run_update(log, log)
            self.assertEqual(log.read_text(), text)
            alias = Path(directory) / "table.json"
            alias.hardlink_to(log)
            self.run_update(alias, log)
            self.assertEqual(log.read_text(), text)

    def test_table_path_is_a_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            table = Path(directory) / "table.json"
            table.mkdir()
            self.run_update(table, log)

    def test_table_parent_is_a_file(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            parent = Path(directory) / "parent"
            parent.write_text("not a directory\n", encoding="utf-8")
            self.run_update(parent / "table.json", log)


if __name__ == "__main__":
    unittest.main()
