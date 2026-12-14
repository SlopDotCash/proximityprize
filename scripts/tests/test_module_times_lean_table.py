"""A Lean source passed as the module-times table must be refused.

``update <table> <logs...>`` already refused a symlinked or hard-linked
table and a table aliasing an input log, but a Lean source is a plain,
unlinked, regular file: ``update ArkLib/Foo.lean build.log`` passed every
check and the final ``write_text`` overwrote the source with the JSON
timing table. The sibling report writers (``sorry_census.py`` and friends)
already refuse a ``.lean`` output; this pins the same refusal here.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import module_times


class LeanTableTest(unittest.TestCase):
    def run_update(self, table, log):
        with patch.object(sys, "argv", [
                "module_times.py", "update", str(table), str(log)]):
            with self.assertRaises(SystemExit) as caught:
                module_times.main()
        self.assertEqual(caught.exception.code, 2)

    def test_existing_lean_source_is_refused_and_intact(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            source = Path(directory) / "Foo.lean"
            text = "theorem foo : True := trivial\n"
            source.write_text(text, encoding="utf-8")
            self.run_update(source, log)
            self.assertEqual(source.read_text(), text)

    def test_new_lean_table_is_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo (1.0s)\n", encoding="utf-8")
            for name in ("New.lean", "New.LEAN"):
                with self.subTest(name=name):
                    table = Path(directory) / name
                    self.run_update(table, log)
                    self.assertFalse(table.exists())


if __name__ == "__main__":
    unittest.main()
