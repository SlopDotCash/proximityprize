"""A BOM at the start of a build log must not hide its first warning."""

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
    "check_warning_log_bom", SCRIPTS / "check-warning-log.py"
)
check_warning_log = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_warning_log)


def run_main(argv):
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class BomLog(unittest.TestCase):
    def test_first_warning_after_bom_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_bytes(
                "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n"
                .encode("utf-8-sig"))
            code, _out, err = run_main(
                ["check-warning-log", str(log), "--path-prefix", "ArkLib/"])
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)

    def test_bom_inventory_still_scopes_the_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_text(
                "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n",
                encoding="utf-8")
            inventory = Path(tmp) / "inventory.json"
            inventory.write_bytes(json.dumps(
                {"files": ["ArkLib/Data/Foo.lean"]}).encode("utf-8-sig"))
            code, _out, err = run_main(
                ["check-warning-log", str(log),
                 "--source-inventory", str(inventory)])
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)

    def test_bom_log_without_warnings_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_bytes("info: build ok\n".encode("utf-8-sig"))
            code, out, _err = run_main(["check-warning-log", str(log)])
            self.assertEqual(code, 0)
            self.assertIn("No matching warnings found.", out)


if __name__ == "__main__":
    unittest.main()
