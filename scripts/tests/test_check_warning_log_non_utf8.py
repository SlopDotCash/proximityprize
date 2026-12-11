"""Non-UTF-8 build logs must not crash the warning gate."""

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
    """Run main() with argv, capturing stdout/stderr; return (exit_code, out, err)."""
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "argv", argv), contextlib.redirect_stdout(
        out
    ), contextlib.redirect_stderr(err):
        return check_warning_log.main(), out.getvalue(), err.getvalue()


class NonUtf8Log(unittest.TestCase):
    def test_non_utf8_warning_is_reported_not_a_crash(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            # A stray non-UTF-8 byte inside a matching warning line.
            log.write_bytes(
                b"warning: ArkLib/Data/Foo.lean:1:2: odd byte \xff in message\n"
            )
            code, _out, err = run_main(
                ["check-warning-log", str(log), "--path-prefix", "ArkLib/"]
            )
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)

    def test_non_utf8_log_without_matching_warnings_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            # Stray bytes on a line that is not a warning at all.
            log.write_bytes(b"info: build ok \xfe\xff\n")
            code, out, _err = run_main(["check-warning-log", str(log)])
            self.assertEqual(code, 0)
            self.assertIn("No matching warnings found.", out)

    def test_utf8_log_still_behaves(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_text(
                "warning: ArkLib/Data/Foo.lean:1:2: unused variable\n", encoding="utf-8"
            )
            code, _out, err = run_main(
                ["check-warning-log", str(log), "--path-prefix", "ArkLib/"]
            )
            self.assertEqual(code, 1)
            self.assertIn("Found 1 matching warnings", err)


if __name__ == "__main__":
    unittest.main()
