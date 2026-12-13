"""A duplicate key in the --source-inventory must fail the gate.

json.loads keeps the last value for a repeated key, so an inventory
spelling "files" twice -- the reviewed file first, another file second --
silently dropped the reviewed file and its warnings escaped the budget
while the gate reported no matching warnings.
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
    "check_warning_log", SCRIPTS / "check-warning-log.py"
)
check_warning_log = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_warning_log)

WARNING = "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n"


def run_main(argv):
    """Run main() with argv, capturing stdout/stderr; return (code, out, err)."""
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class DuplicateInventoryKeys(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.log = Path(self.tmp.name) / "build.log"
        self.log.write_text(WARNING, encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def _run(self, content):
        inv = Path(self.tmp.name) / "inv.json"
        inv.write_text(content, encoding="utf-8")
        return run_main(
            ["check-warning-log", str(self.log), "--source-inventory", str(inv)]
        )

    def test_second_files_key_cannot_drop_the_reviewed_file(self):
        code, out, err = self._run(
            '{"files": ["ArkLib/Data/Foo.lean"],'
            ' "files": ["ArkLib/Other.lean"]}'
        )
        self.assertEqual(code, 1)
        self.assertIn("ERROR: cannot read source inventory", err)
        self.assertIn("duplicate key 'files'", err)
        self.assertNotIn("No matching warnings found.", out)
        self.assertNotIn("Traceback", err)

    def test_duplicate_files_key_is_ambiguous_in_either_order(self):
        code, out, err = self._run(
            '{"files": ["ArkLib/Other.lean"],'
            ' "files": ["ArkLib/Data/Foo.lean"]}'
        )
        self.assertEqual(code, 1)
        self.assertIn("duplicate key 'files'", err)
        self.assertNotIn("No matching warnings found.", out)

    def test_escaped_spelling_of_files_is_still_a_duplicate(self):
        code, _out, err = self._run(
            '{"files": ["ArkLib/Data/Foo.lean"],'
            ' "\\u0066iles": ["ArkLib/Other.lean"]}'
        )
        self.assertEqual(code, 1)
        self.assertIn("duplicate key 'files'", err)

    def test_duplicate_key_in_nested_metadata_is_refused(self):
        code, _out, err = self._run(
            '{"meta": {"revision": "a", "revision": "b"},'
            ' "files": ["ArkLib/Data/Foo.lean"]}'
        )
        self.assertEqual(code, 1)
        self.assertIn("duplicate key 'revision'", err)

    def test_valid_inventory_still_behaves(self):
        code, _out, err = self._run('{"files": ["ArkLib/Data/Foo.lean"]}')
        self.assertEqual(code, 1)
        self.assertIn("Found 1 matching warnings", err)
        code, out, _err = self._run('{"files": ["ArkLib/Other.lean"]}')
        self.assertEqual(code, 0)
        self.assertIn("No matching warnings found.", out)


if __name__ == "__main__":
    unittest.main()
