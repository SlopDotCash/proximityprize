"""A BOM-prefixed build log must not hide its first warning from the gate."""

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

BOM = b"\xef\xbb\xbf"


def run_main(argv):
    """Run main() with argv, capturing stdout/stderr; return (exit_code, out, err)."""
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class BomLog(unittest.TestCase):
    def test_bom_first_warning_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            # A log captured through a Windows/PowerShell redirect.
            log.write_bytes(
                BOM + b"warning: ArkLib/Data/Foo.lean:1:2: unused variable\n"
            )
            code, _out, err = run_main(
                ["check-warning-log", str(log), "--path-prefix", "ArkLib/"]
            )
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)

    def test_bom_log_without_warnings_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_bytes(BOM + b"info: build ok\n")
            code, out, _err = run_main(["check-warning-log", str(log)])
            self.assertEqual(code, 0)
            self.assertIn("No matching warnings found.", out)

    def test_bom_source_inventory_is_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_text(
                "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n",
                encoding="utf-8",
            )
            inventory = Path(tmp) / "inventory.json"
            inventory.write_bytes(BOM + b'{"files": ["ArkLib/Data/Foo.lean"]}')
            code, _out, err = run_main(
                ["check-warning-log", str(log), "--source-inventory", str(inventory)]
            )
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)


if __name__ == "__main__":
    unittest.main()
