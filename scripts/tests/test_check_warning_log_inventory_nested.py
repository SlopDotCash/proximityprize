"""A deeply nested --source-inventory must fail the warning gate cleanly.

The inventory loader caught OSError, UnicodeDecodeError and ValueError
(JSONDecodeError and the duplicate-key refusal), but decoding a deeply
nested inventory raises RecursionError from the JSON decoder first, so
the gate crashed with a traceback instead of its actionable error --
unlike a missing or malformed-JSON inventory, which already fail
cleanly. repair-lake-cache.py already treats a deeply nested manifest
the same way.
"""
import contextlib
import importlib.util
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "check_warning_log", SCRIPTS / "check-warning-log.py")
check_warning_log = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_warning_log)


class DeeplyNestedInventory(unittest.TestCase):
    def test_deeply_nested_inventory_fails_with_clean_error(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text(
                "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n",
                encoding="utf-8")
            inventory = root / "inventory.json"
            inventory.write_text(
                '{"files": ' + "[" * 20000 + "]" * 20000 + "}",
                encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            argv = ["check-warning-log", str(log),
                    "--source-inventory", str(inventory)]
            with patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(out), \
                    contextlib.redirect_stderr(err):
                code = check_warning_log.main()
            self.assertEqual(code, 1)
            self.assertIn("ERROR: cannot read source inventory",
                          err.getvalue())
            self.assertNotIn("Traceback", err.getvalue())
            self.assertNotIn("No matching warnings found.", out.getvalue())


if __name__ == "__main__":
    unittest.main()
