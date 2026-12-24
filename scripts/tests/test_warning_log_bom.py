"""A BOM at a warning line start does not hide the warning.

A captured build log can carry a UTF-8 BOM (a redirected log, or
concatenated captures). The gate matched ``warning: `` only at the very
start of the line, so a BOM-prefixed warning was skipped and the gate
reported no matching warnings with the warning in the log.
"""
import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SPEC = importlib.util.spec_from_file_location(
    "check_warning_log_bom",
    Path(__file__).resolve().parents[1] / "check-warning-log.py")
GATE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GATE)


class WarningLogBomTests(unittest.TestCase):
    def _run(self, payload: bytes) -> int:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_bytes(payload)
            argv = ["check-warning-log.py", str(log),
                    "--path-prefix", "ArkLib/"]
            with mock.patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(io.StringIO()), \
                    contextlib.redirect_stderr(io.StringIO()):
                return GATE.main()

    def test_bom_prefixed_warning_is_reported(self):
        warning = b"warning: ArkLib/Foo.lean:1:1: declaration uses sorry\n"
        self.assertEqual(self._run(b"\xef\xbb\xbf" + warning), 1)
        self.assertEqual(self._run(warning), 1)

    def test_bom_without_warning_still_passes(self):
        self.assertEqual(self._run(b"\xef\xbb\xbfbuild finished\n"), 0)


if __name__ == "__main__":
    unittest.main()
