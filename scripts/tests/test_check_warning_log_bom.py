"""A UTF-8 BOM must not hide the first warning in a build log."""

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


def run_main(argv):
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class BomLog(unittest.TestCase):
    def test_bom_does_not_hide_the_first_warning(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            # A log captured through a tool that prefixes a UTF-8 BOM:
            # decoded as plain utf-8 the first line starts with U+FEFF,
            # so the startswith("warning: ") test missed it and the
            # gate passed with a real warning in the log.
            log.write_bytes(
                b"\xef\xbb\xbfwarning: ArkLib/Data/Foo.lean:1:2: unused\n"
            )
            code, _out, err = run_main(
                ["check-warning-log", str(log), "--path-prefix", "ArkLib/"]
            )
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)

    def test_bom_log_without_warnings_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_bytes(b"\xef\xbb\xbfinfo: build ok\n")
            code, out, _err = run_main(["check-warning-log", str(log)])
            self.assertEqual(code, 0)
            self.assertIn("No matching warnings found.", out)


if __name__ == "__main__":
    unittest.main()
