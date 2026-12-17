"""A malformed --source-inventory must fail the warning gate, never pass it."""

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
    "check_warning_log", SCRIPTS / "check-warning-log.py"
)
check_warning_log = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_warning_log)

WARNING = "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n"


def run_main(argv):
    """Run main() with argv, capturing stdout/stderr; return (exit_code, out, err)."""
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class MalformedInventory(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.log = Path(self.tmp.name) / "build.log"
        self.log.write_text(WARNING, encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def _inventory(self, name, content):
        path = Path(self.tmp.name) / name
        path.write_text(content, encoding="utf-8")
        return path

    def test_malformed_json_fails_with_clean_error(self):
        inv = self._inventory("bad.json", "not json{")
        code, _out, err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: cannot read source inventory", err)
        self.assertNotIn("Traceback", err)

    def test_deeply_nested_json_fails_with_clean_error(self):
        # The JSON decoder can exceed Python’s recursion limit in C.
        depth = 20_000
        inv = self._inventory("deep.json", "[" * depth + "]" * depth)
        code, _out, err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: cannot read source inventory", err)
        self.assertNotIn("Traceback", err)

    def test_missing_files_key_fails_with_clean_error(self):
        inv = self._inventory("nokey.json", "{}")
        code, _out, err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: source inventory", err)
        self.assertIn('"files" list of strings', err)
        self.assertNotIn("Traceback", err)

    def test_files_as_string_fails_closed_instead_of_silently_passing(self):
        # Before the fix, set("ArkLib/Data/Foo.lean") became its characters,
        # no warning path could match, and the gate passed with a real
        # warning in the log.
        inv = self._inventory("str.json", '{"files": "ArkLib/Data/Foo.lean"}')
        code, out, err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: source inventory", err)
        self.assertNotIn("No matching warnings found.", out)

    def test_non_string_entry_fails_with_clean_error(self):
        inv = self._inventory(
            "mixed.json", '{"files": ["ArkLib/Data/Foo.lean", 42]}'
        )
        code, _out, err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: source inventory", err)
        self.assertNotIn("Traceback", err)

    def test_missing_inventory_file_fails_with_clean_error(self):
        code, _out, err = run_main(
            [
                "check-warning-log",
                str(self.log),
                "--source-inventory",
                str(Path(self.tmp.name) / "nope.json"),
            ]
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: cannot read source inventory", err)
        self.assertNotIn("Traceback", err)

    def test_valid_inventory_still_behaves(self):
        inv = self._inventory(
            "good.json", '{"files": ["ArkLib/Data/Foo.lean"]}'
        )
        code, _out, err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )
        self.assertEqual(code, 1)
        self.assertIn("Found 1 matching warnings", err)
        other = self._inventory("other.json", '{"files": ["ArkLib/Other.lean"]}')
        code, out, _err = run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(other)]
        )
        self.assertEqual(code, 0)
        self.assertIn("No matching warnings found.", out)


if __name__ == "__main__":
    unittest.main()
