"""Inventory entries that can never match a warning path fail the gate.

An entry spelled with surrounding whitespace or a trailing slash, such as
``" ArkLib/Foo.lean"`` or ``"ArkLib/Foo.lean/"``, matched no warning path,
so the gate reported no matching warnings with a real warning in the log
instead of refusing the malformed inventory.
"""
import contextlib
import importlib.util
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "check_warning_log", SCRIPTS / "check-warning-log.py"
)
check_warning_log = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_warning_log)

WARNING = "warning: ArkLib/Foo.lean:1:2: unused variable\n"


def run_main(argv):
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class InventorySpellingTests(unittest.TestCase):
    def _run(self, files):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(WARNING, encoding="utf-8")
            inventory = Path(directory) / "inventory.json"
            inventory.write_text(json.dumps({"files": files}), encoding="utf-8")
            return run_main(
                ["check-warning-log", str(log),
                 "--source-inventory", str(inventory)])

    def test_unmatchable_entry_spellings_fail_closed(self):
        for files in (
            [" ArkLib/Foo.lean"],
            ["ArkLib/Foo.lean "],
            ["ArkLib/Foo.lean/"],
            ["./ArkLib/Foo.lean/"],
            ["/"],
        ):
            with self.subTest(files=files):
                code, out, err = self._run(files)
                self.assertEqual(code, 1)
                self.assertIn("ERROR: source inventory", err)
                self.assertNotIn("No matching warnings found.", out)

    def test_plain_and_dot_slash_entries_still_match(self):
        for files in (["ArkLib/Foo.lean"], ["./ArkLib/Foo.lean"]):
            with self.subTest(files=files):
                code, _out, err = self._run(files)
                self.assertEqual(code, 1)
                self.assertIn("Found 1 matching warnings", err)


if __name__ == "__main__":
    unittest.main()
